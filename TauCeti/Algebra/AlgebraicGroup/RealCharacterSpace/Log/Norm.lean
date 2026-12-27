/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.Log.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation

/-!
# The logarithm of the norms of the characters

Let `G = Spec H` be an affine group over `k` and let `K` be a normed field over `k`. A point
`x ∈ G(K)` has a logarithm in the real vector space `a_G = Hom_ℤ(X*_k(G), ℝ)`, namely
```
⟨log x, χ⟩ = log ‖χ(x)‖.
```
This is a homomorphism `G(K) → a_G`, natural in `G`, and continuous when the characters of `G` are
finitely generated. It is the local analogue of the Harish-Chandra map of an adelic group, and
both are instances of `TauCeti.RealCharacterSpace.logHom`.

Suppose now that `H` is spanned by its characters, so that `G` is diagonalizable, that `k` has no
zero divisors and `H` is torsion-free over `k`, as is the case over a field, and that `K` is a
normed algebra over `ℝ`. Then the logarithm has a section `exp : a_G → G(K)`, given by
```
χ (exp a) = exp ⟨a, χ⟩,
```
whose values are the positive real points of `G(K)`. When `K` is moreover proper, the kernel of
the logarithm is compact. For `G = 𝔾ₘ` and `K = ℂ`, the logarithm is `z ↦ log ‖z‖`, its section
has the positive real numbers as values, and its kernel is the unit circle.

## Main declarations

* `TauCeti.RealCharacterSpace.logNorm`: the homomorphism `G(K) → a_G`, with
  `TauCeti.RealCharacterSpace.logNorm_eq_logHom`: it is `logHom` for the norm of `K`.
* `TauCeti.RealCharacterSpace.expPoint`: the homomorphism `a_G → G(K)` for diagonalizable `G`.
* `TauCeti.RealCharacterSpace.logNorm_expPoint`: it is a section of the logarithm.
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

/-- The **logarithm** `G(K) → a_G` of the `K`-points of `G = Spec H` over a normed field `K`,
defined by `⟨log x, χ⟩ = log ‖χ(x)‖` for every character `χ`. As `a_G` is written additively, it
is a homomorphism to `Multiplicative a_G`. -/
def logNorm : WithConv (H →ₐ[k] K) →* Multiplicative (RealCharacterSpace k H) :=
  logHom H (Units.map nnNormHom.toMonoidHom)

/-- The logarithm of the norms of the characters is the logarithm attached to the norm of `K`. -/
theorem logNorm_eq_logHom : logNorm k H K = logHom H (Units.map nnNormHom.toMonoidHom) :=
  (rfl)

variable {k H K}

/-- `⟨log x, χ⟩ = log ‖χ(x)‖`. -/
@[simp]
theorem logNorm_apply (x : WithConv (H →ₐ[k] K)) (χ : GroupLike k H) :
    (logNorm k H K x).toAdd χ = Real.log ‖x.ofConv χ‖ := by
  simp [logNorm]

/-- The logarithm of a point vanishes exactly when every character has norm one there. -/
theorem logNorm_eq_one_iff {x : WithConv (H →ₐ[k] K)} :
    logNorm k H K x = 1 ↔ ∀ χ : GroupLike k H, ‖x.ofConv χ‖ = 1 := by
  rw [logNorm, logHom_eq_one_iff]
  refine forall_congr' fun χ ↦ ?_
  rw [← Units.val_eq_one, ← NNReal.coe_eq_one]
  simp

/-- **Naturality of the logarithm.** For a homomorphism `G → G'` with coordinate map
`φ : H' → H`, the logarithm of the image of `x` is the image under `a(φ)` of the logarithm of
`x`. -/
theorem logNorm_mapDomain {H' : Type*} [Semiring H'] [HopfAlgebra k H'] (φ : H' →ₐc[k] H)
    (x : WithConv (H →ₐ[k] K)) :
    logNorm k H' K (φ.mapDomain x) = .ofAdd (map φ (logNorm k H K x).toAdd) :=
  logHom_mapDomain _ φ x

variable (k H K) in
/-- The logarithm is continuous when the characters of `G` are finitely generated. -/
@[fun_prop]
theorem continuous_logNorm [Group.FG (GroupLike k H)] : Continuous (logNorm k H K) :=
  continuous_logHom H (Continuous.units_map _ continuous_nnNorm)

end LogNorm

section ExpPoint

variable {k H : Type*} [CommRing k] [NoZeroDivisors k] [Semiring H] [HopfAlgebra k H]
  [Module.IsTorsionFree k H] (K : Type*) [NormedField K] [NormedAlgebra ℝ K] [Algebra k K]

/-- The characters `χ ↦ exp ⟨a, χ⟩` of the group of characters of `G`, for `a ∈ a_G`. -/
private def expChar : Multiplicative (RealCharacterSpace k H) →* (GroupLike k H →* Kˣ) where
  toFun a := MonoidHom.toHomUnits
    { toFun χ := algebraMap ℝ K (Real.exp (a.toAdd χ))
      map_one' := by simp
      map_mul' χ ψ := by simp [Real.exp_add] }
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [Real.exp_add]

/-- The **exponential** `a_G → G(K)` of a diagonalizable group `G = Spec H`, defined by
`χ (exp a) = exp ⟨a, χ⟩` for every character `χ`. Its values are the positive real points. -/
def expPoint (hH : Submodule.span k (range (GroupLike.val (R := k) (A := H))) = ⊤) :
    Multiplicative (RealCharacterSpace k H) →* WithConv (H →ₐ[k] K) :=
  (BialgHom.mapDomain (BialgHom.ofClass (GroupLike.evaluationBialgEquiv k H hH).symm)).comp
    (DiagonalizableGroup.pointsMulEquiv.symm.toMonoidHom.comp (expChar K))

variable {K} (hH : Submodule.span k (range (GroupLike.val (R := k) (A := H))) = ⊤)

/-- `χ (exp a) = exp ⟨a, χ⟩`. -/
@[simp]
theorem expPoint_apply (a : Multiplicative (RealCharacterSpace k H)) (χ : GroupLike k H) :
    (expPoint K hH a).ofConv χ = algebraMap ℝ K (Real.exp (a.toAdd χ)) := by
  simp [expPoint, expChar]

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
  WithConv.ofConv_injective <| AlgHom.ext_of_span_groupLike hH' fun χ' ↦ by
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
  have hclosed : IsClosed {x : WithConv (H →ₐ[k] K) | logNorm k H K x = 1} := by
    simp only [logNorm_eq_one_iff, ofPred_forall]
    exact isClosed_iInter fun χ ↦
      isClosed_eq (continuous_eval_ofConv (χ : H)).norm continuous_const
  -- The characters embed `G(K)` as a closed subset of a power of `K`, and the kernel goes to the
  -- product of the unit balls.
  have hemb := (isClosedEmbedding_eval_generators (R := K)
    (TauCeti.Algebra.adjoin_eq_top_of_span_eq_top hH)).comp isHomeomorph_ofConv.isClosedEmbedding
  refine (hemb.isCompact_preimage (isCompact_univ_pi fun _ ↦
    isCompact_closedBall (0 : K) 1)).of_isClosed_subset hclosed fun x hx χ _ ↦ ?_
  simpa using (logNorm_eq_one_iff.1 hx χ).le

end Compact

end TauCeti.RealCharacterSpace
