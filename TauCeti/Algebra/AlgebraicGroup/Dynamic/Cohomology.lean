/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.InducedTrivial
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Extension
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.LinearlyReductive
import Mathlib.Algebra.Group.Ext
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Exact
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.LinearHom
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals

/-!
# Vanishing of the cohomology of a dynamic parabolic subgroup

Let `λ` be a cocharacter of an affine group `G` over a field `k`, and suppose that its dynamic Levi
subgroup `Z(λ)` is linearly reductive. The main example is a Borel subgroup `P(λ)` of a split
reductive group `G`, for which `Z(λ)` is a split maximal torus; the characteristic of `k` is
arbitrary. In characteristic zero, `Z(λ)` may be any reductive group.

This file bounds the cohomology of `P(λ)` by weights: if every weight of `λ` on a representation `M`
is less than `n`, then `Hⁿ(P(λ), M) = 0`. In particular, a representation without positive weights,
such as the trivial one, has no cohomology in positive degree. Consequently an extension of `W` by
`V` splits if every weight of `V` is at most every weight of `W`.

## Proof

Write `P = P(λ)` and `L = Z(λ)`. By the tensor identity, `M ⊗ O(P/L)` is induced from `L`, so it is
injective. The functions on `P/L` have no positive weights and the only ones of weight zero are the
constants (`BialgHom.weightFiltration_inducedTrivial_zero`). So if every weight of `M` is less than
`n + 1`, then every weight of the cokernel `Q` of the embedding `M → M ⊗ O(P/L)`, `m ↦ m ⊗ 1`, is
less than `n`. Since `Hⁿ(P, Q) → Hⁿ⁺¹(P, M)` is surjective, the result follows by induction. In
degree zero, a fixed vector has weight zero.

## Main results

* `BialgHom.isZero_cohomology_of_weightFiltration_eq_bot`: the vanishing theorem for a group which
  is equal to its dynamic parabolic subgroup.
* `BialgHom.isZero_cohomology_parabolic_of_weightFiltration_eq_bot`: the vanishing theorem for
  the dynamic parabolic subgroup of an affine group.
* `BialgHom.isZero_cohomology_succ_parabolic_trivial`: `Hⁿ(P(λ), k) = 0` for `n > 0`.
* `BialgHom.isZero_cohomology_succ_parabolic_linearHom`: `Hⁿ(P(λ), Hom_k(W, V)) = 0` for `n > 0` if
  every weight of `V` is at most every weight of `W`.
* `BialgHom.nonempty_splitting_of_weightFiltration_parabolic`: under the same condition, each
  extension of `W` by `V` splits.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.4.10 and II.4.11, for
  Borel subgroups.
-/

public section

open CategoryTheory Limits TauCeti TauCeti.Cocharacter TauCeti.Comodule
  TauCeti.Comodule.Cohomology
open scoped TensorProduct

universe u v w

namespace BialgHom

attribute [local instance] Comodule.tensor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  (l : H →ₐc[k] LaurentPolynomial k)

/-- If the subgroup defined by `f` is linearly reductive, then the tensor product of any comodule
with the functions on the quotient by that subgroup is injective. By the tensor identity it is
induced from the subgroup. -/
theorem injective_tensor_inducedTrivial {D : Type v} [Semiring D] [Bialgebra k D]
    (f : H →ₐc[k] D) (hD : Coalgebra.IsLinearlyReductive.{u, v, u} k D)
    (M : ComoduleCat.{u, u, max u w} k H) :
    Injective (ComoduleCat.of k H (M ⊗[k] inducedTrivial f)) := by
  let : Comodule k D k := trivial
  let : Comodule k D M := Corestrict f.toCoalgHom
  have := f.toCoalgHom.injective_inducedFunctor_obj_of_isLinearlyReductive.{u, u, v, w} hD
    (ComoduleCat.of k D (M ⊗[k] k))
  exact Injective.of_iso (tensorInducedIso f M k).symm this

/-- **Vanishing of cohomology by weights.** Let `G` be an affine group which is equal to the dynamic
parabolic `P(λ)` of a cocharacter `λ`. Suppose that the subgroup defined by `f` is linearly
reductive and contains the dynamic Levi `Z(λ)`. If every weight of `λ` on `M` is less than `n`, then
`Hⁿ(G, M) = 0`. -/
theorem isZero_cohomology_of_weightFiltration_eq_bot
    (hP : parabolicDefiningHopfIdeal l = ⊥) {D : Type v} [Semiring D] [Bialgebra k D]
    (f : H →ₐc[k] D) (hf : ∀ h, f h = 0 → h ∈ leviDefiningHopfIdeal l)
    (hD : Coalgebra.IsLinearlyReductive.{u, v, u} k D)
    (M : ComoduleCat.{u, u, max u w} k H) (n : ℕ) (hM : l.weightFiltration M n = ⊥) :
    IsZero (cohomology.{u, u, max u w} k H M n) := by
  induction n generalizing M with
  | zero =>
    refine IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr ?_) (cohomologyZeroIso k H M)
    have h (x : fixedSubcomodule k H M) : (x : M) = 0 := by
      have hx := l.cocharacterWeightSpace_le_weightFiltration M (le_refl 0)
        (l.mem_cocharacterWeightSpace.mpr (by
          rw [mem_fixedSubcomodule.mp x.property]
          simp [LaurentPolynomial.T_zero]) : (x : M) ∈ l.cocharacterWeightSpace M 0)
      rwa [← Nat.cast_zero, hM, Submodule.mem_bot] at hx
    exact ⟨fun x y ↦ Subtype.ext ((h x).trans (h y).symm)⟩
  | succ n ih =>
    let : Comodule k D M := Corestrict f.toCoalgHom
    let ι : M ⟶ ComoduleCat.of k H (M ⊗[k] inducedTrivial f) :=
      tensorInducedTrivialLift f (Hom.id k D M)
    have : Mono ι := ConcreteCategory.mono_of_injective ι (tensorInducedTrivialLift_id_injective f)
    have hS := TauCeti.cokernelSequence_shortExact ι
    have : Injective (ShortComplex.cokernelSequence ι).X₂ :=
      injective_tensor_inducedTrivial.{u, v, w} f hD M
    have hδ := epi_δ_of_isZero.{u, u, w} hS n
      (isZero_cohomology_succ_of_injective.{u, u, w} k H _ n)
    refine @IsZero.of_epi _ _ _ _ _ _ hδ (ih _ ?_)
    rw [l.weightFiltration_eq_map_of_surjective _ hS.comoduleCat_surjective_g, eq_bot_iff,
      Submodule.map_le_iff_le_comap]
    refine (l.weightFiltration_tensor_inducedTrivial_le_range f hP hf M hM).trans ?_
    rintro _ ⟨m, rfl⟩
    exact ((ShortComplex.comoduleCat_exact_iff_function_exact _).mp hS.exact).apply_apply_eq_zero m

variable (hL : Coalgebra.IsLinearlyReductive.{u, u, u} k (H ⧸ (leviDefiningHopfIdeal l).toIdeal))
include hL

/-- **Vanishing of the cohomology of a dynamic parabolic by weights.** Suppose that the dynamic Levi
`Z(λ)` is linearly reductive. If every weight of `λ` on a representation `M` of `P(λ)` is less than
`n`, then `Hⁿ(P(λ), M) = 0`. -/
theorem isZero_cohomology_parabolic_of_weightFiltration_eq_bot
    (M : ComoduleCat.{u, u, max u w} k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)) (n : ℕ)
    (hM : l.parabolicCocharacter.weightFiltration M n = ⊥) :
    IsZero (cohomology.{u, u, max u w} k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) M n) :=
  isZero_cohomology_of_weightFiltration_eq_bot l.parabolicCocharacter
    l.parabolicDefiningHopfIdeal_parabolicCocharacter
    (CommHopfAlgCat.quotientMapOfLe (.of k H)
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom
    (fun _ ↦ l.mem_leviDefiningHopfIdeal_parabolicCocharacter) hL M n hM

/-- If `Z(λ)` is linearly reductive and `λ` has no positive weight on `M`, then `Hⁿ(P(λ), M) = 0`
for every `n > 0`. -/
theorem isZero_cohomology_succ_parabolic_of_weightFiltration_one_eq_bot
    (M : ComoduleCat.{u, u, max u w} k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal))
    (hM : l.parabolicCocharacter.weightFiltration M 1 = ⊥) (n : ℕ) :
    IsZero (cohomology.{u, u, max u w} k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) M
      (n + 1)) :=
  l.isZero_cohomology_parabolic_of_weightFiltration_eq_bot hL M (n + 1)
    (eq_bot_iff.mpr ((l.parabolicCocharacter.weightFiltration_antitone M (by omega)).trans hM.le))

/-- If `Z(λ)` is linearly reductive, then `Hⁿ(P(λ), k) = 0` for every `n > 0`. -/
theorem isZero_cohomology_succ_parabolic_trivial (n : ℕ) :
    letI : Comodule k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) k := trivial
    IsZero (cohomology.{u, u, u} k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) k (n + 1)) := by
  let : Comodule k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) k := trivial
  -- The additive group structure of the bundled comodule is rebuilt from its additive monoid.
  convert l.isZero_cohomology_succ_parabolic_of_weightFiltration_one_eq_bot.{u, u} hL
    (ComoduleCat.of k _ k) (by simp) n
  exact AddCommGroup.ext rfl

/-- Suppose that `Z(λ)` is linearly reductive, that every weight of `λ` on `W` is at least `c`, and
that every weight on `V` is at most `c`. Then `Hⁿ(P(λ), Hom_k(W, V)) = 0` for every `n > 0`. -/
theorem isZero_cohomology_succ_parabolic_linearHom
    (W V : ComoduleCat.{u, u, max u w} k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal))
    [Module.Finite k W] {c : ℤ} (hW : l.parabolicCocharacter.weightFiltration W c = ⊤)
    (hV : l.parabolicCocharacter.weightFiltration V (c + 1) = ⊥) (n : ℕ) :
    IsZero (cohomology.{u, u, max u w} k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)
      ((ComoduleCat.linearHomFunctor W).obj V) (n + 1)) :=
  l.isZero_cohomology_succ_parabolic_of_weightFiltration_one_eq_bot hL _
    (l.parabolicCocharacter.weightFiltration_linearHom_eq_bot W V hW hV) n

/-- Suppose that `Z(λ)` is linearly reductive. An extension `0 → V → E → W → 0` of representations
of `P(λ)` splits if every weight of `λ` on `W` is at least `c` and every weight on `V` is at most
`c`. -/
theorem nonempty_splitting_of_weightFiltration_parabolic
    {S : ShortComplex
      (ComoduleCat.{u, u, max u w} k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal))}
    (hS : S.ShortExact) [Module.Finite k S.X₃] {c : ℤ}
    (h₃ : l.parabolicCocharacter.weightFiltration S.X₃ c = ⊤)
    (h₁ : l.parabolicCocharacter.weightFiltration S.X₁ (c + 1) = ⊥) : Nonempty S.Splitting :=
  hS.nonempty_splitting_of_isZero_cohomology
    (l.isZero_cohomology_succ_parabolic_linearHom hL S.X₃ S.X₁ h₃ h₁ 0)

end BialgHom
