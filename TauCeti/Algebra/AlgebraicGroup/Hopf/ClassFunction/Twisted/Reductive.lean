/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Restriction
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Restriction
public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.PinnedAction
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Levi
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter

/-!
# Twisted class functions of a reductive group are determined on a maximal torus

Let `G` be a reductive group over a field of characteristic zero, with a split maximal torus `T`,
and let `σ` be an endomorphism of `G` that preserves `T` and fixes a regular cocharacter `ψ` of
`T`. The centralizer of `ψ` is `T`, so a twisted class function of `G` for `σ` is determined by its
restriction to `T`. In other words, the twisted Chevalley restriction map is injective.

For `σ = 1` every regular cocharacter can be used, and one gets the injectivity in Chevalley's
restriction theorem. If `σ` acts on the characters of `T` through an automorphism of the root datum
that preserves a base, then it fixes the sum `2ρ^∨` of the positive coroots, which is regular. This
applies to an action on `G` by automorphisms that preserve a pinning.

Some condition on `σ` is necessary. For `G = SL₂`, let `σ` be conjugation by a representative `w` of
the nontrivial element of the Weyl group of the diagonal torus `T`. Then `g ↦ tr (g w)` is a nonzero
twisted class function that vanishes on `T`.

The image of the restriction map is not determined here.

## Main results

* `TauCeti.SplitMaximalTorus.eq_zero_of_mem_twistedClassFunctions_of_coordinateMap_eq_zero`: a
  twisted class function that vanishes on `T` is zero.
* `TauCeti.SplitMaximalTorus.twistedClassFunctionsRestrict_injective`: the twisted Chevalley
  restriction map is injective if `σ` preserves `T` and fixes a regular cocharacter of `T`.
* `TauCeti.SplitMaximalTorus.classFunctionsRestrict_injective`: a class function is determined by
  its restriction to `T`.
* `TauCeti.SplitMaximalTorus.RootModel.twistedClassFunctionsRestrict_injective`: injectivity for `σ`
  that acts on `T` through an automorphism of the based root datum.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.twistedClassFunctionsRestrict_injective`:
  injectivity for an action that preserves a pinning.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.3.
* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965), §6,
  for the case `σ = 1`.
-/

public section

open BialgHom TauCeti.DiagonalizableGroup

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] [CharZero k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

/-- **A twisted class function that vanishes on a maximal torus is zero.** Let `T` be a split
maximal torus of a reductive group over a field of characteristic zero, and let `ψ` be a regular
cocharacter of `T`. If `σ` fixes `ψ`, then a twisted class function for `σ` that vanishes on `T` is
zero. -/
theorem eq_zero_of_mem_twistedClassFunctions_of_coordinateMap_eq_zero (T : SplitMaximalTorus k H r)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) {σ : H →ₐc[k] H}
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hσ : (T.coordinateMap.hom.cocharacter ψ).comp σ = T.coordinateMap.hom.cocharacter ψ)
    (hψ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, pairing α ψ ≠ 0)
    {f : H} (hf : f ∈ twistedClassFunctions σ) (h : T.coordinateMap.hom f = 0) : f = 0 := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  refine BialgHom.eq_zero_of_mem_twistedClassFunctions_of_mem_leviDefiningHopfIdeal hσ
    (BialgHom.bigCellCoordinateMap_injective _) hf ?_
  rw [T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hH hψ]
  exact (T.mem_definingIdeal f).mpr h

/-- **Injectivity of the twisted Chevalley restriction map.** Let `T` be a split maximal torus of a
reductive group over a field of characteristic zero. If `σ` acts on the characters of `T` through
`f`, and `f` fixes a regular cocharacter `ψ` of `T`, then a twisted class function for `σ` is
determined by its restriction to `T`. -/
theorem twistedClassFunctionsRestrict_injective (T : SplitMaximalTorus k H r)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) {σ : H →ₐc[k] H}
    {f : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hσ : T.coordinateMap.hom.comp σ =
      (MonoidAlgebra.mapDomainBialgHom k f).comp T.coordinateMap.hom)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ} (hψf : ψ.comp f = ψ)
    (hψ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, pairing α ψ ≠ 0) :
    Function.Injective (twistedClassFunctionsRestrict T.coordinateMap.hom hσ) := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  refine BialgHom.twistedClassFunctionsRestrict_injective_of_cocharacter _ hσ hψf
    (BialgHom.bigCellCoordinateMap_injective _) ?_
  rw [T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hH hψ]
  exact fun f hf ↦ HopfIdeal.mem_toIdeal.mpr
    ((T.mem_definingIdeal f).mpr (BialgHom.mem_ker_toAlgHom_toRingHom.mp hf))

/-- **Injectivity in Chevalley's restriction theorem.** A class function of a reductive group over a
field of characteristic zero is determined by its restriction to a split maximal torus. -/
theorem classFunctionsRestrict_injective (T : SplitMaximalTorus k H r)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) :
    Function.Injective (classFunctionsRestrict T.coordinateMap.hom T.surjective) := by
  have := hH.smooth
  obtain ⟨ψ, hψ⟩ := exists_forall_nontrivialAdjointWeights_pairing_ne_zero T.coordinateMap.hom
  refine (injective_iff_map_eq_zero _).mpr fun p hp ↦ Subtype.ext ?_
  refine T.eq_zero_of_mem_twistedClassFunctions_of_coordinateMap_eq_zero hH (σ := .id k H)
    (BialgHom.comp_id _) hψ ?_ ?_
  · rw [twistedClassFunctions_id]
    exact p.property
  · rw [← coe_classFunctionsRestrict _ T.surjective, hp, ZeroMemClass.coe_zero]

namespace RootModel

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}

/-- **Injectivity for based automorphisms.** Let `T` be a split maximal torus of a
reductive group over a field of characteristic zero. If `σ` acts on the characters of `T` through an
automorphism of the root datum that preserves a base, then a twisted class function for `σ` is
determined by its restriction to `T`. -/
theorem twistedClassFunctionsRestrict_injective {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
    (M : T.RootModel B b) (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {σ : H →ₐc[k] H} {g : P.Aut} (hg : g ∈ b.basedAut)
    (hσ : T.coordinateMap.hom.comp σ =
      (MonoidAlgebra.mapDomainBialgHom k (M.characterAut g).toMonoidHom).comp
        T.coordinateMap.hom) :
    Function.Injective (twistedClassFunctionsRestrict T.coordinateMap.hom hσ) := by
  have := M.finite_index
  -- The cocharacter `2ρ^∨` of `T`.
  let ψ := (M.cocharacterEquiv (twoWeylVector P.flip b.flip)).toAddMonoidHom.toMultiplicative
  have hψ (x : X) : pairing (.ofAdd (M.characterEquiv x)) ψ =
      pairing (.ofAdd x) (P.twoWeylCocharacter b) := by
    rw [P.pairing_ofAdd_twoWeylCocharacter]
    simp [ψ, pairing_def]
  have hψg : ψ.comp (M.characterAut g).toMonoidHom = ψ := by
    refine MonoidHom.ext fun x ↦ Multiplicative.toAdd.injective ?_
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨y, rfl⟩ := M.characterEquiv.surjective x
    have h := P.pairing_ofAdd_smul_twoWeylCocharacter_of_mem_basedAut b hg y
    rw [← hψ, ← hψ] at h
    simpa [pairing_def] using h
  refine T.twistedClassFunctionsRestrict_injective hH hσ hψg fun α hα ↦ ?_
  obtain ⟨i, rfl⟩ := (M.mem_nontrivialAdjointWeights_iff α).mp hα
  rw [hψ]
  exact P.pairing_ofAdd_root_twoWeylCocharacter_ne_zero b i

/-- **Injectivity for an action that preserves a pinning.** Let a monoid `Q` act on a pinned
reductive group over a field of characteristic zero, by a lift of an action on the based root datum.
Then a twisted class function for the automorphism by which `q` acts on points is determined by its
restriction to the torus of the pinning. -/
theorem PinnedAction.twistedClassFunctionsRestrict_injective [Algebra.Smooth k H]
    {p : Pinning k H r} {M : p.torus.RootModel p.borel b} {Q : Type*} [Monoid Q]
    {a : Q →* b.basedAut} (L : M.PinnedAction a) (q : Q) :
    Function.Injective (twistedClassFunctionsRestrict p.torus.coordinateMap.hom
      (L.coordinateMap_comp_coordinate_inv q)) :=
  M.twistedClassFunctionsRestrict_injective p.reductive.reductiveCommHopfAlgProperty
    (inv_mem (a q).property) _

end RootModel

end TauCeti.SplitMaximalTorus
