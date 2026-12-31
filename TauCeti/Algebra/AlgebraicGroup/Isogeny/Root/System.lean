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
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Dominant
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Surjectivity
import TauCeti.Algebra.DirectSum.Supported

/-!
# Isogenies of split reductive groups in terms of characters and roots

Let `G' → G` be a homomorphism of reductive groups over a field of characteristic zero that maps a
split maximal torus `T' = D(X')` of `G'` to a split maximal torus `T = D(X)` of `G`. It is given on
the tori by a homomorphism `p : X → X'` of character lattices. If `p` is injective and maps the
roots of `T` to roots of `T'`, then `G' → G` is dominant. If moreover the cokernel of `p` is finite,
then `G' → G` is an isogeny. No surjectivity or finiteness is assumed for `G' → G` itself.

The proof shows that the differential `𝔤' → 𝔤` is surjective, and bijective if the cokernel is
finite.

* On the tori it is the differential of the dominant homomorphism `T' → T`, so it is surjective. If
  the cokernel is finite, then `T' → T` is an isogeny with étale kernel, and it is bijective.
* It is nonzero on the root space of `T'` for `p α`: if a nonzero root vector `x` goes to zero, then
  so does the element `h = [x, y]` of `Lie T'` in an `sl₂`-triple, and then `h` acts by zero on `x`,
  but `[h, x] = 2x`.
* The root space of `T` for `α` is a line, and it contains the image of the root space of `T'` for
  `p α`, so it is equal to this image.
* It is injective on all root spaces if it is so on `Lie T'`, as `h ≠ 0`.

A homomorphism to a connected group with surjective differential is dominant, and one with
injective differential has finite kernel.

The differential would not be bijective for the Frobenius isogeny, so this proof is special to
characteristic zero.

## Main results

* `TauCeti.SplitMaximalTorus.injective_of_injective_of_forall_mem_nontrivialAdjointWeights`: the
  criterion for dominant homomorphisms.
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

omit [Algebra.FiniteType k H] in
/-- If the differential kills a nonzero root vector `x` of `T'`, then it also kills the coroot
vector `c` of an `sl₂`-triple that contains `x`. -/
private theorem exists_mem_one_of_dualCotangentMap_eq_zero
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    {α : Multiplicative (ULift.{u} (Fin r') →₀ ℤ)} (hα : α ≠ 1)
    {x : Dual k (Bialgebra.CotangentSpace k H')}
    (hx : x ∈ adjointWeightSpace T'.coordinateMap.hom α) (hx₀ : dualCotangentMap φ.hom x = 0)
    (hne : x ≠ 0) :
    ∃ c ∈ adjointWeightSpace T'.coordinateMap.hom 1,
      c ≠ 0 ∧ dualCotangentMap φ.hom c = 0 ∧ ⁅c, x⁆ = 2 • x := by
  obtain ⟨c, hc, y, -, t⟩ := T'.exists_isSl2Triple_of_mem_adjointWeightSpace hH'
    (α := α.toAdd) (fun h0 ↦ hα (toAdd_eq_zero.mp h0)) hx hne
  exact ⟨c, hc, t.h_ne_zero, by rw [← t.lie_e_f, dualCotangentMap_lie, hx₀, zero_lie],
    t.lie_h_e_nsmul⟩

variable (h : T'.coordinateMap.hom.comp φ.hom =
    (MonoidAlgebra.mapDomainBialgHom k p).comp T.coordinateMap.hom)
include h

omit [CharZero k] in
/-- On the tangent vectors of the tori, the differential is that of `D(p)`. -/
private theorem dualCotangentMap_symm_derivationComp (e) :
    dualCotangentMap φ.hom
        (cotangentDualLieEquiv.symm (derivationComp (B := k) T'.coordinateMap.hom e)) =
      cotangentDualLieEquiv.symm (derivationComp T.coordinateMap.hom
        (derivationCompLieHom (MonoidAlgebra.mapDomainBialgHom k p) e)) := by
  rw [cotangentDualLieEquiv_symm_apply, cotangentDualLieEquiv_symm_apply,
    dualCotangentMap_cotangentLinearEquiv_symm, derivationCompLieHom_apply,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← derivationComp_comp, ← derivationComp_comp, h]

omit [CharZero k] in
/-- On the tangent vectors of the tori, the differential vanishes exactly when that of `D(p)`
does. -/
private theorem dualCotangentMap_symm_derivationComp_eq_zero_iff (e) :
    dualCotangentMap φ.hom
        (cotangentDualLieEquiv.symm (derivationComp (B := k) T'.coordinateMap.hom e)) = 0 ↔
      derivationCompLieHom (MonoidAlgebra.mapDomainBialgHom k p) e = 0 := by
  rw [dualCotangentMap_symm_derivationComp h, cotangentDualLieEquiv_symm_apply,
    LinearEquiv.map_eq_zero_iff,
    map_eq_zero_iff _ (derivationComp_injective_of_surjective _ T.surjective)]

variable (hp : Function.Injective p)
include hp

/-- The differential maps `Lie T'` onto `Lie T`. -/
private theorem exists_dualCotangentMap_eq_of_mem_one
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ adjointWeightSpace T.coordinateMap.hom 1) :
    ∃ y, dualCotangentMap φ.hom y = x := by
  obtain ⟨e, rfl⟩ := T.exists_eq_derivationComp_of_mem_adjointWeightSpace_one hH hx
  obtain ⟨e', rfl⟩ := CommHopfAlgCat.Hom.derivationCompLieHom_surjective_of_injective
    (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k p))
    (MonoidAlgebra.mapDomain_injective hp) k e
  exact ⟨_, dualCotangentMap_symm_derivationComp h e'⟩

/-- The differential is injective on the root space for `p α` if `α` is nontrivial. -/
private theorem eq_zero_of_mem_adjointWeightSpace_of_dualCotangentMap_eq_zero
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)} (hα : α ≠ 1)
    {x : Dual k (Bialgebra.CotangentSpace k H')}
    (hx : x ∈ adjointWeightSpace T'.coordinateMap.hom (p α)) (hx₀ : dualCotangentMap φ.hom x = 0) :
    x = 0 := by
  by_contra hne
  -- The coroot vector of an `sl₂`-triple goes to zero, so it acts on `x` by zero.
  obtain ⟨c, hc, -, he, h2⟩ := exists_mem_one_of_dualCotangentMap_eq_zero hH'
    (fun h0 ↦ hα ((map_eq_one_iff p hp).mp h0)) hx hx₀ hne
  obtain ⟨e, rfl⟩ := T'.exists_eq_derivationComp_of_mem_adjointWeightSpace_one hH' hc
  rw [dualCotangentMap_symm_derivationComp_eq_zero_iff h] at he
  have heα : Bialgebra.CounitAlgebra.algEquivSelf k _ k (e (MonoidAlgebra.single (p α) 1)) = 0 := by
    have := congrArg (Bialgebra.CounitAlgebra.algEquivSelf k _ k)
      (DFunLike.congr_fun he (MonoidAlgebra.single α 1))
    rw [derivationCompLieHom_apply, algEquivSelf_derivationComp_apply, zero_apply, map_zero] at this
    -- The coordinate map of `D(p)` sends the character `α` to `p α`.
    rwa [BialgHom.coe_toAlgHom, MonoidAlgebra.mapDomainBialgHom_single] at this
  rw [lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace e hx, heα,
    zero_smul] at h2
  exact hne ((smul_eq_zero_iff_right two_ne_zero).mp h2.symm)

/-- The differential is surjective if `p` is injective and the roots of `T` go to roots of `T'`. -/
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
  let := adjointComodule (R := k) (H := H)
  rw [h, adjointWeightSpace_eq_weightSpace, BialgHom.comp_toCoalgHom,
    DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp_of_injective _ _ hp,
    ← adjointWeightSpace_eq_weightSpace] at hy'
  obtain ⟨c, rfl⟩ := T.exists_smul_eq_of_mem_adjointWeightSpace hH (α := α.toAdd)
    (fun h0 ↦ hα₁ (Multiplicative.toAdd.injective h0)) hy'
    (fun h0 ↦ hy₀ (eq_zero_of_mem_adjointWeightSpace_of_dualCotangentMap_eq_zero h hp hH' hα₁ hy
      h0)) hx
  exact ⟨c • y, map_smul _ _ _⟩

/-- **A criterion for dominance.** Over a field of characteristic zero, let `Spec H' → Spec H` be a
homomorphism of reductive groups that restricts to `D(p) : D(X') → D(X)` on split maximal tori. If
`p : X → X'` is injective and maps roots to roots, then the homomorphism is dominant: it is
injective on coordinate rings. -/
theorem injective_of_injective_of_forall_mem_nontrivialAdjointWeights
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    (hroot : ∀ α ∈ nontrivialAdjointWeights T.coordinateMap.hom,
      p α ∈ nontrivialAdjointWeights T'.coordinateMap.hom) :
    Function.Injective φ.hom := by
  refine CommHopfAlgCat.injective_of_surjective_differential (D := k) hH.geometricallyConnected
    φ.hom ?_
  rw [show ⇑(derivationCompLieHom (B := k) φ.hom) = derivationComp φ.hom from
    funext (derivationCompLieHom_apply φ.hom)]
  refine φ.hom.cotangentSpaceMap_injective_iff_derivationComp_surjective.mp ?_
  rw [← LinearMap.dualMap_surjective_iff, ← dualCotangentMap_eq_dualMap]
  exact dualCotangentMap_surjective h hp hH hH' hroot

variable [Finite (_ ⧸ p.range)]

/-- The differential is injective on `Lie T'`. -/
private theorem eq_zero_of_mem_one_of_dualCotangentMap_eq_zero
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    {x : Dual k (Bialgebra.CotangentSpace k H')}
    (hx : x ∈ adjointWeightSpace T'.coordinateMap.hom 1) (hx₀ : dualCotangentMap φ.hom x = 0) :
    x = 0 := by
  obtain ⟨e, rfl⟩ := T'.exists_eq_derivationComp_of_mem_adjointWeightSpace_one hH' hx
  rw [dualCotangentMap_symm_derivationComp_eq_zero_iff h, map_eq_zero_iff _
      (DiagonalizableGroup.derivationCompLieHom_mapDomainBialgHom_bijective k hp
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit).injective] at hx₀
  rw [hx₀, map_zero, map_zero]

/-- The differential of a homomorphism from a reductive group is injective if its restriction to
split maximal tori is an isogeny. -/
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
    obtain ⟨c, hc, hc₀, hc', -⟩ := exists_mem_one_of_dualCotangentMap_eq_zero hH' hα hx hx₀ hne
    exact hc₀ (eq_zero_of_mem_one_of_dualCotangentMap_eq_zero h hp hH' hc hc')
  let : DecidableEq (SplitTorus.characterGroup (ULift.{u} (Fin r'))) := Classical.decEq _
  -- The differential respects the decompositions into weight spaces.
  let _ := (isInternal_adjointWeightSpace T'.coordinateMap.hom).chooseDecomposition
  let _ := (isInternal_adjointWeightSpace (T'.coordinateMap.hom.comp φ.hom)).chooseDecomposition
  have hinj := (dualCotangentMap φ.hom).injective_comp_subtype_iSup_of_injOn (S := Set.univ)
    (fun α _ hx ↦ φ.hom.dualCotangentMap_mem_adjointWeightSpace _ α hx) fun α _ ↦
      LinearMap.disjoint_ker_iff_injOn.mp (LinearMap.disjoint_ker.mpr (hroot α))
  have htop (x) : x ∈ ⨆ α : (Set.univ : Set (SplitTorus.characterGroup (ULift.{u} (Fin r')))),
      adjointWeightSpace T'.coordinateMap.hom α := by
    rw [iSup_subtype, iSup_univ, (isInternal_adjointWeightSpace _).submodule_iSup_eq_top]
    exact Submodule.mem_top
  intro x y hxy
  exact congrArg Subtype.val (@hinj ⟨x, htop x⟩ ⟨y, htop y⟩
    (by simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using hxy))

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
    (injective_of_injective_of_forall_mem_nontrivialAdjointWeights h hp hH hH' hroot) hb.injective

end Field

end TauCeti.SplitMaximalTorus
