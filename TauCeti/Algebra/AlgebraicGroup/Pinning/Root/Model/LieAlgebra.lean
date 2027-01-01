/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction
public import TauCeti.Algebra.Lie.KacMoody.Pinning
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Root.Datum
import TauCeti.Algebra.AlgebraicGroup.Pinning.PositiveRoot
import TauCeti.Algebra.AlgebraicGroup.Reductive.Coroot
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# The Lie algebra of a pinned reductive group

Let `G` be a split reductive group over a field `k` of characteristic zero with a pinning, and let
the based root datum `(P, b)` be realized on its torus `T` by a root model `M`
(`TauCeti.SplitMaximalTorus.RootModel`). This file shows that `Lie G` is pinned in the sense of Lie
algebras, by `Lie T` and the simple root vectors.

The Lie algebra of `T` consists of the vectors `M.torusVector v` for the additive maps `v : X → k`
on the weight lattice, where `v x` is the derivative of the weight `x`. The space of these maps with
the simple roots and coroots is the realization `b.cartanRealization k`. Every nonzero root vector
is the raising element of an `sl₂`-triple whose semisimple element is the coroot, because the
reflection in the root is induced by a rational point of the normalizer of `T`. This needs no
pinning, and it applies to the simple root vectors.
The simple root vectors, the lowering elements and `Lie T` satisfy the Chevalley relations and
generate `Lie G`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.torusVector`: the vector of `Lie T` with given derivatives of
  the weights.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.lie_torusVector`: the action of `Lie T` on a root space.
* `TauCeti.SplitMaximalTorus.RootModel.exists_isSl2Triple_of_mem_adjointWeightSpace`: every nonzero
  root vector belongs to an `sl₂`-triple whose semisimple element is the coroot.
* `TauCeti.SplitMaximalTorus.RootModel.isPositiveRoot_root_iff`: the positive roots for the Borel
  subgroup of the pinning are those of the base.
* `TauCeti.SplitMaximalTorus.RootModel.exists_isSl2Triple`: the `sl₂`-triple of a simple root
  vector.
* `TauCeti.SplitMaximalTorus.RootModel.exists_isPinning`: the pinning of `Lie G`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 21 and 23.
* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §1.1–1.3.
-/

public section

open Module

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

section TorusVector

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {R : Type u} [CommRing R]
  [ConnectedSpace (PrimeSpectrum R)]
  {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {r : ℕ} {P : RootDatum ι X Y} {b : P.Base}
  {T : SplitMaximalTorus R H r} {B : HopfIdeal R H} (M : T.RootModel B b)

/-- **The vector of `Lie T` that differentiates the weights by `v`**, for an additive map `v` from
the weight lattice of the root datum to the base ring. -/
noncomputable def torusVector : (X →ₗ[ℤ] R) →ₗ[R] Dual R (Bialgebra.CotangentSpace R H) :=
  BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom ∘ₗ
    (M.characterEquiv.congrLeft R R).toLinearMap

/-- `M.torusVector v` is the tangent vector of the torus whose derivative of each character is the
value of `v` at the corresponding weight. -/
theorem torusVector_apply (v : X →ₗ[ℤ] R) :
    M.torusVector v = BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ)
      T.coordinateMap.hom (v ∘ₗ M.characterEquiv.symm.toLinearMap) := by
  have h : M.characterEquiv.congrLeft R R v = v ∘ₗ M.characterEquiv.symm.toLinearMap :=
    LinearMap.ext fun _ ↦ LinearEquiv.congrLeft_apply_apply ..
  rw [torusVector, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h]

/-- The vector `M.torusVector v` of `Lie T` determines the additive map `v` of derivatives of the
weights. -/
theorem torusVector_injective : Function.Injective M.torusVector :=
  (BialgHom.tangentVector_injective (X := ULift.{u} (Fin r) →₀ ℤ) _ T.surjective).comp
    (M.characterEquiv.congrLeft R R).injective

/-- Every tangent vector of the torus is `M.torusVector v` for some `v`. -/
theorem range_torusVector : LinearMap.range M.torusVector =
    LinearMap.range (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ)
      T.coordinateMap.hom) :=
  LinearEquiv.range_comp ..

/-- `M.torusVector v` acts on the root space of a weight `x` by the scalar `v x`. -/
theorem lie_torusVector (v : X →ₗ[ℤ] R) {x : X}
    {y : Dual R (Bialgebra.CotangentSpace R H)}
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
      (Multiplicative.ofAdd (M.characterEquiv x))) :
    ⁅M.torusVector v, y⁆ = v x • y := by
  rw [torusVector_apply, BialgHom.lie_tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) _ _ hy]
  simp

/-- The vectors `M.torusVector v` commute, since the torus is commutative. -/
@[simp]
theorem lie_torusVector_torusVector (v w : X →ₗ[ℤ] R) :
    ⁅M.torusVector v, M.torusVector w⁆ = 0 := by
  rw [torusVector_apply, torusVector_apply,
    BialgHom.lie_tangentVector_tangentVector (X := ULift.{u} (Fin r) →₀ ℤ)]

end TorusVector

section Coroot

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k] [CharZero k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ} {P : RootDatum ι X Y}
  {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (M : T.RootModel B b)

/-- **The coroots of a root model.** In a reductive group over a field of characteristic zero, every
nonzero vector `x` of the root space of a root `αᵢ` belongs to an `sl₂`-triple whose lowering
element is a root vector of `-αᵢ`, and whose semisimple element differentiates each weight `χ` to
`⟨χ, αᵢ^∨⟩`. -/
theorem exists_isSl2Triple_of_mem_adjointWeightSpace
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (i : ι)
    {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
      (Multiplicative.ofAdd (M.characterEquiv (P.root i)))) (hx₀ : x ≠ 0) :
    ∃ y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
      (Multiplicative.ofAdd (-M.characterEquiv (P.root i))),
      IsSl2Triple (M.torusVector (Algebra.linearMap ℤ k ∘ₗ P.coroot' i)) x y := by
  have hα : M.characterEquiv (P.root i) ≠ 0 := by simpa using P.ne_zero i
  obtain ⟨h, -, y, hy, t⟩ := T.exists_isSl2Triple_of_mem_adjointWeightSpace hH hα hx hx₀
  obtain ⟨g, hg⟩ := M.exists_normalizerCharacterHom_apply_eq_reflection i
  have hh := T.eq_tangentVector_of_isSl2Triple hH
    (β := P.coroot' i ∘ₗ M.characterEquiv.symm.toLinearMap) (by simp) (g := g)
    (fun χ ↦ by simpa [RootPairing.reflection_apply] using hg (M.characterEquiv.symm χ)) t hx hy
  refine ⟨y, hy, ?_⟩
  rwa [torusVector_apply, LinearMap.comp_assoc, ← hh]

end Coroot

section Pinning

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k] [CharZero k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} (M : p.torus.RootModel p.borel b)

/-- **The positive roots of a pinned group are those of the base**: the root space of `αᵢ` lies in
the Lie algebra of the Borel subgroup of the pinning exactly when `αᵢ` is positive for `b`. -/
@[simp]
theorem isPositiveRoot_root_iff (i : ι) :
    p.torus.IsPositiveRoot p.borel (M.characterEquiv (P.root i)) ↔ b.IsPos i := by
  obtain ⟨ht, h⟩ := p.torus.exists_isPositiveRoot_iff_pos p.reductive p.isBorel p.borel_le_torus
  have key {j : ι} (hj : b.IsPos j) : 0 < ht (M.characterEquiv (P.root j)) := by
    have h0 : 0 ≤ ht (M.characterEquiv (P.root j)) := by
      have hmem := b.isPos_iff_root_mem_closure.mp hj
      generalize P.root j = z at hmem
      induction hmem using AddSubmonoid.closure_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        exact ((h _ (M.root_mem_nontrivialAdjointWeights i)).2.mp
          ((M.isSimpleRoot_root_iff i).mpr hi).isPositiveRoot).le
      | zero => simp
      | add x y _ _ hx hy => simpa using add_nonneg hx hy
    exact h0.lt_of_ne' (h _ (M.root_mem_nontrivialAdjointWeights j)).1
  refine (h _ (M.root_mem_nontrivialAdjointWeights i)).2.trans ⟨fun hi ↦ ?_, key⟩
  let := P.indexNeg
  refine (RootPairing.Base.IsPos.or_neg b i).resolve_right fun hn ↦ ?_
  exact hi.not_gt (by simpa using key hn)

/-- **The simple coroots of the pinning.** The simple root vector of a node `i` belongs to an
`sl₂`-triple whose lowering element is a root vector of `-αᵢ`, and whose semisimple element is the
simple coroot of the realization of the based root datum. -/
theorem exists_isSl2Triple (i : b.support) :
    ∃ y ∈ Derivation.adjointWeightSpace p.torus.coordinateMap.hom
      (Multiplicative.ofAdd (-M.characterEquiv (P.root i))),
      IsSl2Triple (M.torusVector ((b.cartanRealization k).coroot i)) (M.simpleRootVector i) y := by
  have h : (b.cartanRealization k).coroot i = Algebra.linearMap ℤ k ∘ₗ P.coroot' i := by
    ext x
    simp
  rw [h]
  exact M.exists_isSl2Triple_of_mem_adjointWeightSpace p.reductive.reductiveCommHopfAlgProperty i
    (M.simpleRootVector_mem i) (M.simpleRootVector_ne_zero i)

/-- **The Lie algebra of a pinned reductive group in characteristic zero is pinned.** A model of the
based root datum `(P, b)` on the torus of the pinning gives a pinning of `Lie G` along the
realization of `(P, b)`: the Cartan space maps to `Lie T`, and the raising generators are the
simple root vectors. -/
theorem exists_isPinning :
    ∃ F, KacMoody.IsPinning (b.cartanRealization k) M.torusVector M.simpleRootVector F := by
  have hH := p.reductive.reductiveCommHopfAlgProperty
  choose F hF t using M.exists_isSl2Triple
  have hneg (v : X →ₗ[ℤ] k) (i : b.support) :
      ⁅M.torusVector v, F i⁆ = -((b.cartanRealization k).root i v • F i) := by
    rw [M.lie_torusVector v (x := -P.root i) (by simpa only [map_neg] using hF i), map_neg,
      neg_smul, RootPairing.Base.cartanRealization_root_apply]
  refine ⟨F, .of_isNoetherian (by simp) M.lie_torusVector_torusVector
    (fun v i ↦ by
      rw [M.lie_torusVector v (M.simpleRootVector_mem i),
        RootPairing.Base.cartanRealization_root_apply]) hneg (fun i ↦ (t i).lie_e_f)
    fun i j hij ↦ ?_, M.torusVector_injective, ?_⟩
  · -- The difference of two simple roots is neither zero nor a root.
    have hmem := Derivation.lie_mem_adjointWeightSpace_ofAdd (A := ULift.{u} (Fin r) →₀ ℤ)
      (γ := M.characterEquiv (P.root i - P.root j)) (by rw [map_sub, sub_eq_add_neg])
      (M.simpleRootVector_mem i) (hF j)
    rwa [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights ?_ ?_,
      Submodule.mem_bot] at hmem
    · rw [ne_eq, ofAdd_eq_one, EmbeddingLike.map_eq_zero_iff, sub_eq_zero,
        P.root.injective.eq_iff, ← Subtype.ext_iff]
      exact hij
    · rw [M.mem_nontrivialAdjointWeights_iff]
      rintro ⟨l, hl⟩
      exact b.sub_notMem_range_root i.property j.property
        ⟨l, M.characterEquiv.injective (Multiplicative.ofAdd.injective hl)⟩
  · refine p.torus.eq_top_of_adjointWeightSpace_le hH p.isBorel p.borel_le_torus
      (fun x hx ↦ ?_) fun α hα ↦ ?_
    · rw [p.torus.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH,
        ← M.range_torusVector] at hx
      exact LieSubalgebra.subset_lieSpan (.inl (.inl hx))
    · obtain ⟨i, hi, rfl⟩ := (M.isSimpleRoot_iff α).mp hα
      have hα₀ := hα.isPositiveRoot.ne_zero
      constructor <;> intro x hx
      · obtain ⟨c, rfl⟩ := p.torus.exists_smul_eq_of_mem_adjointWeightSpace hH hα₀
          (M.simpleRootVector_mem ⟨i, hi⟩) (M.simpleRootVector_ne_zero ⟨i, hi⟩) hx
        exact LieSubalgebra.smul_mem _ c (LieSubalgebra.subset_lieSpan (.inl (.inr ⟨_, rfl⟩)))
      · obtain ⟨c, rfl⟩ := p.torus.exists_smul_eq_of_mem_adjointWeightSpace hH
          (neg_ne_zero.mpr hα₀) (hF ⟨i, hi⟩) (t ⟨i, hi⟩).f_ne_zero hx
        exact LieSubalgebra.smul_mem _ c (LieSubalgebra.subset_lieSpan (.inr ⟨_, rfl⟩))

end Pinning

end TauCeti.SplitMaximalTorus.RootModel
