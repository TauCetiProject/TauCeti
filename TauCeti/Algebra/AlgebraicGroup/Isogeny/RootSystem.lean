/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Isogeny
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Central
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Surjectivity
import TauCeti.Algebra.DirectSum.Module

/-!
# Isogenies of split reductive groups in terms of characters and roots

Let `G' → G` be a homomorphism of reductive groups over a field of characteristic zero that maps a
split maximal torus `T' = D(X')` of `G'` to a split maximal torus `T = D(X)` of `G`. It is given on
the tori by a homomorphism `p : X → X'` of character lattices. If `p` is injective with finite
cokernel and maps the roots of `T` to roots of `T'`, then `G' → G` is an isogeny. No surjectivity
or finiteness is assumed for `G' → G` itself.

The proof shows that the differential `𝔤' → 𝔤` is bijective.

* On the tori it is the differential of the isogeny `T' → T`, which has étale kernel.
* It is injective on root spaces: if a nonzero root vector `x` goes to zero, then so does the
  element `h = [x, y]` of `Lie T'` in an `sl₂`-triple, but `h ≠ 0`.
* The root space of `T` for `α` is a line, and it contains the image of the root space of `T'` for
  `p α`, so it is equal to this image.

A homomorphism to a connected group with surjective differential is dominant, and one with
injective differential has finite kernel.

The differential would not be bijective for the Frobenius isogeny, so this proof is special to
characteristic zero.

## Main results

* `TauCeti.SplitMaximalTorus.isIsogeny_of_injective_of_forall_mem_nontrivialAdjointWeights`: the
  criterion for isogenies.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.16.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 23.
-/

public section

open CategoryTheory Module

namespace TauCeti.SplitMaximalTorus

universe u

section Field

open Derivation

variable {k : Type u} [Field k] [CharZero k] {H H' : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.FiniteType k H'] {r r' : ℕ} {T : SplitMaximalTorus k H r}
  {T' : SplitMaximalTorus k H' r'} {φ : H ⟶ H'}
  {p : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin r') →₀ ℤ)}

omit [Algebra.FiniteType k H] [Algebra.FiniteType k H'] in
/-- The differential of `D(X') → D(X)` is bijective if `X → X'` is injective with finite
cokernel. -/
private theorem derivationCompLieHom_mapDomain_bijective (hp : Function.Injective p)
    [Finite (_ ⧸ p.range)] :
    Function.Bijective (derivationCompLieHom (B := k) (MonoidAlgebra.mapDomainBialgHom k p)) := by
  have hi := (DiagonalizableGroup.isCentralIsogeny_mapDomainBialgHom_of_injective_of_finite_quotient
    k p hp).isIsogeny
  exact hi.derivationCompLieHom_bijective_of_etaleKernel
    hi.algebraEtale_quotient_kernelHopfIdeal_of_charZero

variable (h : T'.coordinateMap.hom.comp φ.hom =
    (MonoidAlgebra.mapDomainBialgHom k p).comp T.coordinateMap.hom)
  (hp : Function.Injective p) [Finite (_ ⧸ p.range)]
include h hp

/-- The differential maps `Lie T'` onto `Lie T`. -/
private theorem exists_dualCotangentMap_eq_of_mem_one
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ adjointWeightSpace T.coordinateMap.hom 1) :
    ∃ y, dualCotangentMap φ.hom y = x := by
  have hx' := (T.mem_adjointWeightSpace_one_iff hH).mp hx
  rw [T.lieSubalgebra_definingIdeal, LieHom.mem_range] at hx'
  obtain ⟨e, he⟩ := hx'
  obtain ⟨e', rfl⟩ := (derivationCompLieHom_mapDomain_bijective hp).surjective e
  refine ⟨cotangentLinearEquiv.symm (derivationCompLieHom (B := k) T'.coordinateMap.hom e'),
    cotangentLinearEquiv.injective ?_⟩
  rw [cotangentLinearEquiv_dualCotangentMap, LinearEquiv.apply_symm_apply, ← he,
    ← derivationCompLieHom_apply, ← LieHom.comp_apply, ← LieHom.comp_apply,
    ← derivationCompLieHom_comp, ← derivationCompLieHom_comp, h]

/-- The differential is injective on `Lie T'`. -/
private theorem eq_zero_of_mem_one_of_dualCotangentMap_eq_zero
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    {x : Dual k (Bialgebra.CotangentSpace k H')}
    (hx : x ∈ adjointWeightSpace T'.coordinateMap.hom 1) (hx₀ : dualCotangentMap φ.hom x = 0) :
    x = 0 := by
  have hx' := (T'.mem_adjointWeightSpace_one_iff hH').mp hx
  rw [T'.lieSubalgebra_definingIdeal, LieHom.mem_range] at hx'
  obtain ⟨e, he⟩ := hx'
  have h0 : (derivationCompLieHom (B := k) T.coordinateMap.hom)
      (derivationCompLieHom (B := k) (MonoidAlgebra.mapDomainBialgHom k p) e) = 0 := by
    rw [← LieHom.comp_apply, ← derivationCompLieHom_comp, ← h, derivationCompLieHom_comp,
      LieHom.comp_apply, he, derivationCompLieHom_apply, ← cotangentLinearEquiv_dualCotangentMap,
      hx₀, map_zero]
  have he₀ : e = 0 := (derivationCompLieHom_mapDomain_bijective hp).injective <|
    derivationCompLieHom_injective_of_surjective _ T.surjective (by rw [h0, map_zero, map_zero])
  exact cotangentLinearEquiv.injective (by rw [← he, he₀, map_zero, map_zero])

/-- The differential of a homomorphism from a reductive group is injective if its restriction to
a split maximal torus has finite kernel. -/
private theorem dualCotangentMap_injective
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H')) :
    Function.Injective (dualCotangentMap φ.hom) := by
  -- On a root space: the coroot vector of an `sl₂`-triple would be in the kernel.
  have hroot (α : Multiplicative (ULift.{u} (Fin r') →₀ ℤ)) :
      ∀ x ∈ adjointWeightSpace T'.coordinateMap.hom α, dualCotangentMap φ.hom x = 0 → x = 0 := by
    intro x hx hx₀
    by_cases hα : α = 1
    · exact eq_zero_of_mem_one_of_dualCotangentMap_eq_zero h hp hH' (hα ▸ hx) hx₀
    by_contra hne
    obtain ⟨c, hc, y, -, t⟩ := T'.exists_isSl2Triple_of_mem_adjointWeightSpace hH'
      (α := α.toAdd) (fun h0 ↦ hα (toAdd_eq_zero.mp h0)) hx hne
    refine t.h_ne_zero (eq_zero_of_mem_one_of_dualCotangentMap_eq_zero h hp hH' hc ?_)
    apply cotangentLinearEquiv.injective
    rw [← t.lie_e_f, cotangentLinearEquiv_dualCotangentMap, ← cotangentDualLieEquiv_apply,
      LieEquiv.map_lie, ← derivationCompLieHom_apply, LieHom.map_lie, derivationCompLieHom_apply,
      cotangentDualLieEquiv_apply, ← cotangentLinearEquiv_dualCotangentMap, hx₀]
    simp
  let : DecidableEq (SplitTorus.characterGroup (ULift.{u} (Fin r'))) := Classical.decEq _
  have hi := isInternal_adjointWeightSpace T'.coordinateMap.hom
  let f α := dualCotangentMap φ.hom ∘ₗ (adjointWeightSpace T'.coordinateMap.hom α).subtype
  have hf : Function.Injective (DirectSum.toModule k _ _ f) := by
    refine iSupIndep.directSum_toModule_injective ?_ fun α ↦ ?_
    · refine (isInternal_adjointWeightSpace
        (T'.coordinateMap.hom.comp φ.hom)).submodule_iSupIndep.mono fun α ↦ ?_
      rintro _ ⟨x, rfl⟩
      exact φ.hom.dualCotangentMap_mem_adjointWeightSpace _ _ x.property
    · exact (injective_iff_map_eq_zero _).mpr fun x hx ↦ Subtype.ext (hroot α x x.property hx)
  intro x y hxy
  obtain ⟨x, rfl⟩ := hi.surjective x
  obtain ⟨y, rfl⟩ := hi.surjective y
  refine congrArg _ (hf ?_)
  have hcomp : DirectSum.toModule k _ _ f =
      dualCotangentMap φ.hom ∘ₗ DirectSum.coeLinearMap _ := by
    ext; simp [f]
  rw [hcomp]
  exact hxy

/-- The differential is surjective if the roots of `T` go to roots of `T'`. -/
private theorem dualCotangentMap_surjective
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    (hroot : ∀ α ∈ nontrivialAdjointWeights T.coordinateMap.hom,
      p α ∈ nontrivialAdjointWeights T'.coordinateMap.hom) :
    Function.Surjective (dualCotangentMap φ.hom) := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← sup_iSup_adjointWeightSpace_eq_top T.coordinateMap.hom]
  refine sup_le (fun x hx ↦ exists_dualCotangentMap_eq_of_mem_one h hp hH hx)
    (iSup₂_le fun α hα x hx ↦ ?_)
  have hα₁ : α ≠ 1 := (mem_nontrivialAdjointWeights.mp hα).1
  obtain ⟨-, hne⟩ := mem_nontrivialAdjointWeights.mp (hroot α hα)
  obtain ⟨y, hy, hy₀⟩ := (Submodule.ne_bot_iff _).mp hne
  have hy' := φ.hom.dualCotangentMap_mem_adjointWeightSpace _ _ hy
  -- As `p` is injective, the weight space of `p α` is that of `α`.
  have hpre : p ⁻¹' {p α} = {α} := by
    ext β
    simp [hp.eq_iff]
  rw [h, adjointWeightSpace_mapDomainBialgHom_comp, hpre] at hy'
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at hy'
  obtain ⟨c, rfl⟩ := T.exists_smul_eq_of_mem_adjointWeightSpace hH (α := α.toAdd)
    (fun h0 ↦ hα₁ (Multiplicative.toAdd.injective h0)) hy'
    (fun h0 ↦ hy₀ (dualCotangentMap_injective h hp hH' (h0.trans (map_zero _).symm))) hx
  exact ⟨c • y, map_smul _ _ _⟩

/-- **A criterion for isogenies of split reductive groups.** Over a field of characteristic zero,
let `Spec H' → Spec H` be a homomorphism of reductive groups that restricts to `D(p) : D(X') → D(X)`
on split maximal tori. If `p : X → X'` is injective with finite cokernel and maps roots to roots,
then the homomorphism is an isogeny. -/
theorem isIsogeny_of_injective_of_forall_mem_nontrivialAdjointWeights
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    (hroot : ∀ α ∈ nontrivialAdjointWeights T.coordinateMap.hom,
      p α ∈ nontrivialAdjointWeights T'.coordinateMap.hom) :
    CommHopfAlgCat.IsIsogeny φ := by
  have hd : Function.Bijective (dualCotangentMap φ.hom) :=
    ⟨dualCotangentMap_injective h hp hH', dualCotangentMap_surjective h hp hH hH' hroot⟩
  have hb : Function.Bijective (derivationCompLieHom (B := k) φ.hom) := by
    rw [show ⇑(derivationCompLieHom (B := k) φ.hom) = derivationComp φ.hom from
      funext (derivationCompLieHom_apply φ.hom)]
    exact BialgHom.derivationComp_bijective_of_dualCotangentMap_bijective k hd
  exact CommHopfAlgCat.isIsogeny_of_injective_of_derivationCompLieHom_injective
    (CommHopfAlgCat.injective_of_surjective_differential hH.geometricallyConnected φ.hom
      hb.surjective) hb.injective

end Field

end TauCeti.SplitMaximalTorus
