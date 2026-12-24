/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation

/-!
# The logarithm of the norms of the characters

Let `G = Spec H` be an affine group over `k` and let `K` be a normed field over `k`. A point
`x ∈ G(K)` has a logarithm in the real vector space `a_G = Hom_ℤ(X*_k(G), ℝ)`, namely
```
⟨log x, χ⟩ = log ‖χ(x)‖.
```
This is a homomorphism `G(K) → a_G`, natural in `G`, and continuous when the characters of `G` are
finitely generated. It is the local analogue of the Harish-Chandra map of an adelic group.

Suppose now that `H` is spanned by its characters, so that `G` is diagonalizable, and that `K` is a
normed algebra over `ℝ`. Then the logarithm has a section `exp : a_G → G(K)`, given by
```
χ (exp a) = exp ⟨a, χ⟩,
```
whose values are the positive real points of `G(K)`. When `K` is moreover proper, the kernel of
the logarithm is compact. So `G(K)` is the product of a compact group and a real vector space. For
`G = 𝔾ₘ` and `K = ℂ` this is the polar decomposition of `ℂˣ`.

## Main declarations

* `TauCeti.RealCharacterSpace.logNorm`: the homomorphism `G(K) → a_G`.
* `TauCeti.RealCharacterSpace.expPoint`: the homomorphism `a_G → G(K)` for diagonalizable `G`.
* `TauCeti.RealCharacterSpace.logNorm_expPoint`: it is a section of the logarithm.
* `TauCeti.RealCharacterSpace.continuous_withConv_iff_groupLike`: continuity into `G(K)` is tested
  on characters for diagonalizable `G`.
* `TauCeti.RealCharacterSpace.isCompact_setOf_logNorm_eq_one`: the kernel of the logarithm is
  compact for diagonalizable `G` and proper `K`.

## References

* A. Borel, *Automorphic L-functions*, §§8–10.
* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3.
-/

public section

noncomputable section

open Set WithConv
open TauCeti.PointTopology

namespace TauCeti.RealCharacterSpace

section LogNorm

variable (k H K : Type*) [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  [NormedField K] [Algebra k K]

variable {k H K} in
/-- The value of a character at a point of `G` is not zero. -/
private theorem ofConv_groupLike_ne_zero (x : WithConv (H →ₐ[k] K)) (χ : GroupLike k H) :
    x.ofConv χ ≠ 0 :=
  GroupLike.val_characterValue χ x ▸ Units.ne_zero _

/-- The **logarithm** `G(K) → a_G` of the `K`-points of `G = Spec H` over a normed field `K`,
defined by `⟨log x, χ⟩ = log ‖χ(x)‖` for every character `χ`. As `a_G` is written additively, it
is a homomorphism to `Multiplicative a_G`. -/
def logNorm : WithConv (H →ₐ[k] K) →* Multiplicative (RealCharacterSpace k H) where
  toFun x := .ofAdd <| mk (fun χ ↦ Real.log ‖x.ofConv χ‖) fun χ ψ ↦ by
    rw [GroupLike.val_mul, map_mul, norm_mul, Real.log_mul] <;>
      simp [ofConv_groupLike_ne_zero]
  map_one' := congrArg Multiplicative.ofAdd (ext fun χ ↦ by simp)
  map_mul' x y := congrArg Multiplicative.ofAdd <| ext fun χ ↦ by
    simp only [mk_apply, toAdd_ofAdd, add_apply]
    rw [← GroupLike.val_characterValue, map_mul, Units.val_mul, norm_mul, Real.log_mul] <;>
      simp [ofConv_groupLike_ne_zero]

variable {k H K}

/-- `⟨log x, χ⟩ = log ‖χ(x)‖`. -/
@[simp]
theorem logNorm_apply (x : WithConv (H →ₐ[k] K)) (χ : GroupLike k H) :
    (logNorm k H K x).toAdd χ = Real.log ‖x.ofConv χ‖ :=
  mk_apply _ _ χ

/-- The logarithm of a point vanishes exactly when every character has norm one there. -/
theorem logNorm_eq_one_iff {x : WithConv (H →ₐ[k] K)} :
    logNorm k H K x = 1 ↔ ∀ χ : GroupLike k H, ‖x.ofConv χ‖ = 1 := by
  rw [← toAdd_eq_zero]
  refine ⟨fun h χ ↦ ?_, fun h ↦ ext fun χ ↦ by simp [h χ]⟩
  refine Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 (ofConv_groupLike_ne_zero x χ)) ?_
  rw [← logNorm_apply, h, zero_apply]

/-- **Naturality of the logarithm.** For a homomorphism `G → G'` with coordinate map
`φ : H' → H`, the logarithm of the image of `x` is the image under `a(φ)` of the logarithm of
`x`. -/
theorem logNorm_mapDomain {H' : Type*} [Semiring H'] [HopfAlgebra k H'] (φ : H' →ₐc[k] H)
    (x : WithConv (H →ₐ[k] K)) :
    logNorm k H' K (φ.mapDomain x) = .ofAdd (map φ (logNorm k H K x).toAdd) := by
  apply Multiplicative.toAdd.injective
  ext χ'
  simp

variable (k H K) in
/-- The logarithm is continuous when the characters of `G` are finitely generated. -/
@[fun_prop]
theorem continuous_logNorm [Group.FG (GroupLike k H)] : Continuous (logNorm k H K) := by
  refine continuous_ofAdd.comp (f := fun x ↦ (logNorm k H K x).toAdd)
    (continuous_iff.2 fun χ ↦ ?_)
  simp only [logNorm_apply]
  exact (continuous_eval_ofConv (χ : H)).norm.log fun x ↦
    norm_ne_zero_iff.2 (ofConv_groupLike_ne_zero x χ)

end LogNorm

section ExpPoint

/-- Two points of a group with coordinate algebra spanned by its characters agree when all
characters agree on them. -/
private theorem point_ext {k H K : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
    [CommSemiring K] [Algebra k K]
    (hH : Submodule.span k (range (GroupLike.val (R := k) (A := H))) = ⊤)
    {x y : WithConv (H →ₐ[k] K)} (h : ∀ χ : GroupLike k H, x.ofConv χ = y.ofConv χ) : x = y :=
  WithConv.ofConv_injective <| AlgHom.toLinearMap_injective <| LinearMap.ext_on_range hH h

/-- When `H` is spanned by its characters, a map into the points of `G = Spec H` is continuous
exactly when its value at each character is. -/
theorem continuous_withConv_iff_groupLike {k H K X : Type*} [CommSemiring k] [Semiring H]
    [HopfAlgebra k H] [CommSemiring K] [Algebra k K] [TopologicalSpace K]
    [IsTopologicalSemiring K] [TopologicalSpace X]
    (hH : Submodule.span k (range (GroupLike.val (R := k) (A := H))) = ⊤)
    {g : X → WithConv (H →ₐ[k] K)} :
    Continuous g ↔ ∀ χ : GroupLike k H, Continuous fun x ↦ (g x).ofConv χ := by
  refine ⟨fun hg χ ↦ (continuous_eval_ofConv (χ : H)).comp hg, fun hg ↦ ?_⟩
  refine continuous_withConv_iff.2 fun h ↦ ?_
  have hh : h ∈ Submodule.span k (range (GroupLike.val (R := k) (A := H))) := hH ▸ trivial
  induction hh using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨χ, rfl⟩ := h
    exact hg χ
  | zero => simpa using continuous_const
  | add _ _ _ _ h₁ h₂ => simpa only [map_add] using h₁.fun_add h₂
  | smul c _ _ h₁ =>
    simp_rw [map_smul, Algebra.smul_def]
    exact continuous_const.fun_mul h₁

variable {k H : Type*} [CommRing k] [NoZeroDivisors k] [Semiring H] [HopfAlgebra k H]
  [Module.IsTorsionFree k H] (K : Type*) [NormedField K] [NormedAlgebra ℝ K] [Algebra k K]

/-- The point `exp a` of a diagonalizable group, as an algebra homomorphism. -/
private def expAlgHom (hH : Submodule.span k (range (GroupLike.val (R := k) (A := H))) = ⊤)
    (a : RealCharacterSpace k H) : H →ₐ[k] K :=
  (MonoidAlgebra.lift k K (GroupLike k H)
    { toFun χ := algebraMap ℝ K (Real.exp (a χ))
      map_one' := by simp
      map_mul' χ ψ := by simp [Real.exp_add] }).comp
    (GroupLike.evaluationBialgEquiv k H hH).symm.toAlgEquiv.toAlgHom

private theorem expAlgHom_apply
    (hH : Submodule.span k (range (GroupLike.val (R := k) (A := H))) = ⊤)
    (a : RealCharacterSpace k H) (χ : GroupLike k H) :
    expAlgHom K hH a χ = algebraMap ℝ K (Real.exp (a χ)) := by
  have h : (GroupLike.evaluationBialgEquiv k H hH).symm.toAlgEquiv.toAlgHom (χ : H) =
      MonoidAlgebra.single χ 1 := GroupLike.evaluationBialgEquiv_symm_val k H hH χ
  rw [expAlgHom, AlgHom.comp_apply, h]
  simp

/-- The **exponential** `a_G → G(K)` of a diagonalizable group `G = Spec H`, defined by
`χ (exp a) = exp ⟨a, χ⟩` for every character `χ`. Its values are the positive real points. -/
def expPoint (hH : Submodule.span k (range (GroupLike.val (R := k) (A := H))) = ⊤) :
    Multiplicative (RealCharacterSpace k H) →* WithConv (H →ₐ[k] K) where
  toFun a := toConv (expAlgHom K hH a.toAdd)
  map_one' := point_ext hH fun χ ↦ by simp [expAlgHom_apply]
  map_mul' a b := point_ext hH fun χ ↦ by
    rw [← GroupLike.val_characterValue χ (_ * _), (χ.characterValue K).map_mul]
    simp [expAlgHom_apply, Real.exp_add]

variable {K} (hH : Submodule.span k (range (GroupLike.val (R := k) (A := H))) = ⊤)

/-- `χ (exp a) = exp ⟨a, χ⟩`. -/
@[simp]
theorem expPoint_apply (a : Multiplicative (RealCharacterSpace k H)) (χ : GroupLike k H) :
    (expPoint K hH a).ofConv χ = algebraMap ℝ K (Real.exp (a.toAdd χ)) :=
  expAlgHom_apply K hH a.toAdd χ

/-- The exponential is a section of the logarithm. -/
@[simp]
theorem logNorm_expPoint (a : Multiplicative (RealCharacterSpace k H)) :
    logNorm k H K (expPoint K hH a) = a := by
  apply Multiplicative.toAdd.injective
  ext χ
  simp

variable (K) in
/-- The exponential is injective. -/
theorem expPoint_injective : Function.Injective (expPoint K hH) :=
  Function.LeftInverse.injective (logNorm_expPoint hH)

/-- **Naturality of the exponential.** For a homomorphism `G → G'` of diagonalizable groups with
coordinate map `φ : H' → H`, the image of `exp a` is the exponential of the image of `a`. -/
theorem mapDomain_expPoint {H' : Type*} [Semiring H'] [HopfAlgebra k H']
    [Module.IsTorsionFree k H']
    (hH' : Submodule.span k (range (GroupLike.val (R := k) (A := H'))) = ⊤) (φ : H' →ₐc[k] H)
    (a : Multiplicative (RealCharacterSpace k H)) :
    φ.mapDomain (expPoint K hH a) = expPoint K hH' (.ofAdd (map φ a.toAdd)) :=
  point_ext hH' fun χ' ↦ by
    rw [BialgHom.mapDomain_apply_apply, ← BialgHom.val_mapGroupLike, expPoint_apply]
    simp

variable (K) in
/-- The exponential is continuous. -/
@[fun_prop]
theorem continuous_expPoint : Continuous (expPoint K hH) := by
  refine (continuous_withConv_iff_groupLike hH).2 fun χ ↦ ?_
  simp only [expPoint_apply]
  exact (continuous_algebraMap ℝ K).comp
    (Real.continuous_exp.comp ((continuous_apply χ).comp continuous_toAdd))

end ExpPoint

section Compact

variable {k H K : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [NormedField K] [ProperSpace K] [Algebra k K]

/-- **The kernel of the logarithm of a diagonalizable group is compact.** When `H` is spanned by
its characters, the points of `G = Spec H` over a proper normed field at which every character has
norm one form a compact set. -/
theorem isCompact_setOf_logNorm_eq_one
    (hH : Submodule.span k (range (GroupLike.val (R := k) (A := H))) = ⊤) :
    IsCompact {x : WithConv (H →ₐ[k] K) | logNorm k H K x = 1} := by
  -- Every coordinate function is bounded on the kernel, as a linear combination of characters.
  have hbound (h : H) : ∃ r, ∀ x : WithConv (H →ₐ[k] K), logNorm k H K x = 1 →
      ‖x.ofConv h‖ ≤ r := by
    have hh : h ∈ Submodule.span k (range (GroupLike.val (R := k) (A := H))) := hH ▸ trivial
    induction hh using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨χ, rfl⟩ := h
      exact ⟨1, fun x hx ↦ (logNorm_eq_one_iff.1 hx χ).le⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨r, hr⟩ := h₁
      obtain ⟨s, hs⟩ := h₂
      exact ⟨r + s, fun x hx ↦ by
        simpa using (norm_add_le _ _).trans (add_le_add (hr x hx) (hs x hx))⟩
    | smul c _ _ h₁ =>
      obtain ⟨r, hr⟩ := h₁
      refine ⟨‖algebraMap k K c‖ * r, fun x hx ↦ ?_⟩
      rw [map_smul, Algebra.smul_def, norm_mul]
      exact mul_le_mul_of_nonneg_left (hr x hx) (norm_nonneg _)
  choose r hr using hbound
  have hclosed : IsClosed {x : WithConv (H →ₐ[k] K) | logNorm k H K x = 1} := by
    simp only [logNorm_eq_one_iff, ofPred_forall]
    exact isClosed_iInter fun χ ↦
      isClosed_eq (continuous_eval_ofConv (χ : H)).norm continuous_const
  have hemb : Topology.IsClosedEmbedding fun (x : WithConv (H →ₐ[k] K)) (h : H) ↦ x.ofConv h :=
    (isClosedEmbedding_eval_generators (k := k) (a := (id : H → H)) (by simp)).comp
      isHomeomorph_ofConv.isClosedEmbedding
  exact (hemb.isCompact_preimage (isCompact_univ_pi fun h ↦
    isCompact_closedBall (0 : K) (r h))).of_isClosed_subset hclosed fun x hx h _ ↦ by
      simpa using hr h x hx

end Compact

end TauCeti.RealCharacterSpace
