/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Map
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Character
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Limit
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.ClosedSubgroup

/-!
# Dynamic subgroups of cocharacters through a diagonalizable subgroup

Let `π : H →ₐc[R] R[X]` present a group morphism `D(X) → G = Spec H` from the diagonalizable
group of a commutative group `X`, for instance a chosen split maximal torus `T`. A cocharacter
`ψ : X →* Multiplicative ℤ` of `D(X)` gives the cocharacter `λ = π.cocharacter ψ` of `G`.

The `λ`-weights of the adjoint representation are read off from the `D(X)`-weights through the
pairing: the `λ`-weight space of weight `n` is the sum of the `D(X)`-weight spaces `𝔤_χ` with
`⟨χ, ψ⟩ = n`. Consequently, with finite projective cotangent module,

* `Lie P_G(λ)` is the sum of the `𝔤_χ` with `⟨χ, ψ⟩ ≥ 0`;
* `Lie U_G(λ)` is the sum of the `𝔤_χ` with `⟨χ, ψ⟩ > 0`;
* `Lie Z_G(λ)` is the sum of the `𝔤_χ` with `⟨χ, ψ⟩ = 0`.

The homomorphism `D(X) → G` factors through the dynamic Levi `Z_G(λ)`; when `π` is surjective, this
says that the closed subgroup `D(X)` of `G` is contained in `Z_G(λ)`. None of these statements needs
a field, smoothness, reductivity or maximality of the diagonalizable subgroup.

The cocharacter `ψ` is regular if `⟨χ, ψ⟩ ≠ 0` for every nontrivial adjoint weight `χ`. Then
`Lie Z_G(λ) = 𝔤_1`. A split torus has regular cocharacters when the cotangent module is finite
projective.

The functions on `G` are sums of weight vectors for the action of `D(X)` by conjugation
(`BialgHom.conjugation_weight_induction_on`). If `h` has weight `χ`, then it has weight `⟨χ, ψ⟩` for
the action of `𝔾ₘ` by conjugation through `λ`.

## Main declarations

* `BialgHom.conjugationAlgHom_cocharacter`: conjugation by `λ` on functions is the conjugation
  coaction of `D(X)`, evaluated at the generic point of `ψ`.
* `BialgHom.conjugationAlgHom_cocharacter_of_conjugationCoactAlgHom_eq`: conjugation by `λ` on a
  function of weight `χ` for `D(X)`.
* `BialgHom.adjointWeightSpace_cocharacter` and `BialgHom.iSup_adjointWeightSpace_cocharacter`:
  the `λ`-weight spaces and their sums in terms of the `D(X)`-weight spaces.
* `BialgHom.adjointWeightSpace_cocharacter_eq_bot_iff`: a nonzero integer `n` is not a `λ`-weight
  exactly when no nontrivial adjoint weight `χ` of `D(X)` has `⟨χ, ψ⟩ = n`.
* `BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_toSubmodule`,
  `BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule` and
  `BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule`: the Lie algebras of
  `P_G(λ)`, `U_G(λ)` and `Z_G(λ)` in `D(X)`-weight spaces.
* `BialgHom.mapDomain_mem_levi_cocharacter`: the points of `D(X)` map into `Z_G(λ)`, whether or
  not `π` is surjective.
* `BialgHom.HasConjugationWeight.mapDomain_mem_levi_cocharacter_iff`: a point `x(a)` of a subgroup
  `𝔾ₐ` normalized through the character `α` lies in `Z_G(λ)` if and only if `⟨α, ψ⟩ = 0` or `a = 0`.
* `BialgHom.HasConjugationWeight.mapDomain_mem_parabolic_cocharacter_iff`: the point `x(a)` lies in
  `P_G(λ)` if and only if `0 ≤ ⟨α, ψ⟩` or `a = 0`.
* `BialgHom.leviDefiningHopfIdeal_cocharacter_le_ker` and
  `BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_ker`: `D(X) → G` factors through `Z_G(λ)`
  and `P_G(λ)`.
* `BialgHom.leviDefiningHopfIdeal_cocharacter_eq_kerOfSurjective_iff`: `Z_G(λ)` is the closed
  subgroup `D(X)` exactly when the functions vanishing on `D(X)` vanish on `Z_G(λ)`. In that case
  the points of `Z_G(λ)` are those of `D(X)` (`BialgHom.mem_levi_cocharacter_iff_mem_range`).
* `BialgHom.existsUnique_groupLike_liftBialgHom_eq_single`: if `D(X) → G` is a closed immersion with
  image `Z_G(λ)`, then every character of `D(X)` extends uniquely to a character of `P_G(λ)`.
* `BialgHom.exists_comp_eq_mk_parabolic_comp_conjugationCoeff_zero`: over a semisimple base ring,
  if the image of `D(X)` contains `Z_G(λ)`, the function `p ↦ f(lim p)` on `P_G(-λ)`, with the limit
  taken under `-λ`, depends linearly on the restriction of the function `f` to `D(X)`.
* `BialgHom.mem_nontrivialAdjointWeights_liftBialgHom_parabolicDefiningHopfIdeal_iff`: the
  nontrivial `D(X)`-weights on the Lie algebra of `P_G(λ)` are the nontrivial adjoint weights `χ`
  of `G` with `⟨χ, ψ⟩ ≥ 0`.
* `BialgHom.mem_nontrivialAdjointWeights_liftBialgHom_iff_of_eq_leviDefiningHopfIdeal` and
  `BialgHom.map_adjointWeightSpace_liftBialgHom_of_eq_leviDefiningHopfIdeal`: the nontrivial
  `D(X)`-weights on the Lie algebra of `Z_G(λ)` are the nontrivial adjoint weights `χ` of `G` with
  `⟨χ, ψ⟩ = 0`, with the same weight spaces.
* `BialgHom.mem_weylGroup_liftBialgHom_iff_of_eq_leviDefiningHopfIdeal`: the Weyl group of `D(X)` in
  `Z_G(λ)` is the stabilizer of `ψ` in the Weyl group of `D(X)` in `G`.
* `BialgHom.mem_range_mapDomain_sup_unipotent_cocharacter_iff`: the subgroup generated by the
  points of `D(X)` and of `U_G(λ)` consists of the products of two such points.
* `BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule_of_pairing_ne_zero`:
  `Lie Z_G(λ) = 𝔤_1` for regular `ψ`.
* `BialgHom.exists_forall_nontrivialAdjointWeights_pairing_ne_zero`: a split torus has a cocharacter
  `ψ` with `⟨χ, ψ⟩ ≠ 0` for every nontrivial adjoint weight `χ`, if the cotangent module of `G` is
  finite projective.
* `TauCeti.SplitMaximalTorus.leviDefiningHopfIdeal_cocharacter_le_definingIdeal`: the case of a
  chosen split maximal torus `T`, with `π = T.coordinateMap.hom`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

namespace BialgHom

open TauCeti

universe u v w

section ConjugationWeight

open Cocharacter TensorProduct WithConv

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X] (π : H →ₐc[R] MonoidAlgebra R X)

/-- **Conjugation by a cocharacter through `D(X)` is a specialization of conjugation by `D(X)`.** On
functions, conjugation by the cocharacter of `ψ` is the conjugation coaction of `D(X)` followed by
evaluation of the factor `R[X]` at the generic point of `ψ`. -/
theorem conjugationAlgHom_cocharacter (ψ : X →* Multiplicative ℤ) :
    conjugationAlgHom (π.cocharacter ψ) =
      (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R H (LaurentPolynomial H))
        (genericPoint H ((BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ)).ofConv
          fun _ _ ↦ .all _ _).comp (conjugationCoactAlgHom π) := by
  have hg : genericPoint H (π.cocharacter ψ) = mapDomain π
      (genericPoint H ((BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ)) := by
    rw [genericPoint_eq_pointsHom, ← cocharacter_id_comp, pointsHom_comp, genericPoint_eq_pointsHom]
  have hc : toConv (IsScalarTower.toAlgHom R H (LaurentPolynomial H)) =
      constPoint H (toConv (AlgHom.id R H)) := by
    rw [constPoint_apply, ofConv_toConv, AlgHom.comp_id]
  rw [conjugationAlgHom_def, conjugate_apply, hg, comp_conjugationCoactAlgHom]
  simp [hc]

variable {π} in
/-- If the function `h` on `G` has weight `χ` for the action of `D(X)` by conjugation, then it has
weight `⟨χ, ψ⟩` for the action of `𝔾ₘ` by conjugation through the cocharacter of `ψ`. -/
theorem conjugationAlgHom_cocharacter_of_conjugationCoactAlgHom_eq {h : H} {χ : X}
    (hh : conjugationCoactAlgHom π h = h ⊗ₜ MonoidAlgebra.single χ 1) (ψ : X →* Multiplicative ℤ) :
    conjugationAlgHom (π.cocharacter ψ) h =
      AddMonoidAlgebra.single (DiagonalizableGroup.pairing χ ψ) h := by
  rw [conjugationAlgHom_cocharacter, AlgHom.comp_apply, hh]
  simp [genericPoint_ofConv, DiagonalizableGroup.pairing_def, cocharacter_id_single]

end ConjugationWeight

section Levi

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X] (π : H →ₐc[R] MonoidAlgebra R X)

/-- The image in `G` of every point of the diagonalizable group `D(X)` lies in the dynamic Levi
subgroup of each cocharacter through `D(X)`. No surjectivity of `π` is needed. -/
-- Match `mapDomain π t` before `BialgHom.mapDomain_apply` unfolds it to a composition.
@[simp↓]
theorem mapDomain_mem_levi_cocharacter {A : Type*} [CommRing A] [Algebra R A]
    (ψ : X →* Multiplicative ℤ) (t : WithConv (MonoidAlgebra R X →ₐ[R] A)) :
    BialgHom.mapDomain π t ∈ Cocharacter.levi A (π.cocharacter ψ) :=
  (conjugatesBy_mapDomain t).mem_levi ψ.comp_id

/-- The homomorphism `D(X) → G` factors through the dynamic Levi subgroup of each cocharacter
through `D(X)`: the functions vanishing there restrict to zero on `D(X)`. No surjectivity of `π` is
needed. -/
theorem leviDefiningHopfIdeal_cocharacter_le_ker (ψ : X →* Multiplicative ℤ) :
    (Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ)).toIdeal ≤
      RingHom.ker π.toAlgHom.toRingHom := by
  have h := π.mapDomain_mem_levi_cocharacter ψ (WithConv.toConv (AlgHom.id R (MonoidAlgebra R X)))
  rwa [mem_levi_iff_toIdeal_le_ker, BialgHom.mapDomain_apply, WithConv.ofConv_toConv,
    WithConv.ofConv_toConv, AlgHom.id_comp] at h

/-- If `D(X)` is a closed subgroup of `G`, then it is always contained in the dynamic Levi `Z_G(λ)`
of a cocharacter `λ` through it. The two are equal exactly when every function that vanishes on
`D(X)` vanishes on `Z_G(λ)`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_kerOfSurjective_iff (hπ : Function.Surjective π)
    {ψ : X →* Multiplicative ℤ} :
    Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ) = HopfIdeal.kerOfSurjective π hπ ↔
      ∀ h, π h = 0 → h ∈ Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ) := by
  refine ⟨fun h _ hx ↦ h ▸ (HopfIdeal.mem_kerOfSurjective π hπ).mpr hx, fun h ↦
    le_antisymm (fun _ hx ↦ (HopfIdeal.mem_kerOfSurjective π hπ).mpr ?_)
      fun _ hx ↦ h _ ((HopfIdeal.mem_kerOfSurjective π hπ).mp hx)⟩
  exact mem_ker_toAlgHom_toRingHom.mp (π.leviDefiningHopfIdeal_cocharacter_le_ker ψ hx)

/-- If the closed subgroup `D(X)` of `G` is the dynamic Levi `Z_G(λ)`, then the points of `Z_G(λ)`
are the points of `D(X)`. -/
theorem mem_levi_cocharacter_iff_mem_range (hπ : Function.Surjective π)
    {ψ : X →* Multiplicative ℤ}
    (hψ : ∀ h, π h = 0 → h ∈ Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ))
    {A : Type*} [CommRing A] [Algebra R A] {g : WithConv (H →ₐ[R] A)} :
    g ∈ Cocharacter.levi A (π.cocharacter ψ) ↔ g ∈ (π.mapDomain (A := A)).range := by
  rw [← HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range π hπ (.of R A),
    ← (π.leviDefiningHopfIdeal_cocharacter_eq_kerOfSurjective_iff hπ).mpr hψ,
    Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal]

/-- The homomorphism `D(X) → G` factors through the dynamic parabolic subgroup of each cocharacter
through `D(X)`: the functions vanishing there restrict to zero on `D(X)`. -/
theorem parabolicDefiningHopfIdeal_cocharacter_le_ker (ψ : X →* Multiplicative ℤ) :
    (Cocharacter.parabolicDefiningHopfIdeal (π.cocharacter ψ)).toIdeal ≤
      RingHom.ker π.toAlgHom.toRingHom :=
  le_trans (HopfIdeal.toIdeal_le_toIdeal.mpr
      (Cocharacter.parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _))
    (π.leviDefiningHopfIdeal_cocharacter_le_ker ψ)

/-- The points of `D(X)` normalize the dynamic unipotent subgroup `U_G(λ)`, so the subgroup which
the two generate consists of the products of a point of `D(X)` and a point of `U_G(λ)`. -/
theorem mem_range_mapDomain_sup_unipotent_cocharacter_iff {A : Type*} [CommRing A] [Algebra R A]
    {ψ : X →* Multiplicative ℤ} {g : WithConv (H →ₐ[R] A)} :
    g ∈ (BialgHom.mapDomain (A := A) π).range ⊔ Cocharacter.unipotent A (π.cocharacter ψ) ↔
      ∃ t, ∃ u ∈ Cocharacter.unipotent A (π.cocharacter ψ), BialgHom.mapDomain π t * u = g := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right] at hg
    · obtain ⟨_, ⟨t, rfl⟩, u, hu, rfl⟩ := hg
      exact ⟨t, u, hu, rfl⟩
    · refine Subgroup.le_normalizer_iff.mpr ?_
      rintro _ ⟨t, rfl⟩ u hu
      exact Cocharacter.conj_mem_unipotent
        (Cocharacter.levi_le_parabolic (π.mapDomain_mem_levi_cocharacter ψ t)) hu
  · rintro ⟨t, u, hu, rfl⟩
    exact Subgroup.mul_mem_sup ⟨t, rfl⟩ hu

open AdditiveGroup Cocharacter LaurentPolynomial in
/-- **A subgroup `𝔾ₐ` in the centralizer of a cocharacter.** Let `x : 𝔾ₐ → G` be a closed subgroup
that `D(X)` normalizes through the character `α`, and let `ψ` be a cocharacter of `D(X)`. The point
`x(a)` lies in the centralizer of the cocharacter of `ψ` exactly when `⟨α, ψ⟩ = 0` or `a = 0`. -/
theorem HasConjugationWeight.mapDomain_mem_levi_cocharacter_iff {R H X A : Type*} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [CommGroup X] [CommRing A] [Algebra R A]
    {x : H →ₐc[R] SymmetricAlgebra R R} {π : H →ₐc[R] MonoidAlgebra R X} {α : X}
    (h : x.HasConjugationWeight π α) (hx : Function.Surjective x)
    (ψ : X →* Multiplicative ℤ) (a : A) :
    x.mapDomain (gaPointsMulEquiv.symm (.ofAdd a)) ∈ levi A (π.cocharacter ψ) ↔
      DiagonalizableGroup.pairing α ψ = 0 ∨ a = 0 := by
  have hT (n : ℤ) : C a * T n = C a ↔ n = 0 ∨ a = 0 := by
    rw [← single_eq_C_mul_T, ← single_eq_C, AddMonoidAlgebra.single_inj]
    tauto
  rw [mem_levi_iff, h.conjugate_mapDomain, constPoint_mapDomain_gaPointsMulEquiv_symm,
    (mapDomain_injective_of_surjective x hx).eq_iff]
  simp [hT]

open AdditiveGroup Cocharacter LaurentPolynomial in
/-- **A subgroup `𝔾ₐ` in the dynamic parabolic subgroup of a cocharacter.** Let `x : 𝔾ₐ → G` be a
closed subgroup that `D(X)` normalizes through the character `α`, and let `ψ` be a cocharacter of
`D(X)`. The point `x(a)` lies in the dynamic parabolic subgroup of the cocharacter of `ψ` exactly
when `0 ≤ ⟨α, ψ⟩` or `a = 0`. -/
theorem HasConjugationWeight.mapDomain_mem_parabolic_cocharacter_iff {R H X A : Type*} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [CommGroup X] [CommRing A] [Algebra R A]
    {x : H →ₐc[R] SymmetricAlgebra R R} {π : H →ₐc[R] MonoidAlgebra R X} {α : X}
    (h : x.HasConjugationWeight π α) (hx : Function.Surjective x)
    (ψ : X →* Multiplicative ℤ) (a : A) :
    x.mapDomain (gaPointsMulEquiv.symm (.ofAdd a)) ∈ parabolic A (π.cocharacter ψ) ↔
      0 ≤ DiagonalizableGroup.pairing α ψ ∨ a = 0 := by
  constructor
  · intro hp
    obtain ⟨y, hy⟩ := hx (SymmetricAlgebra.ι R R 1)
    refine (le_or_gt 0 _).imp_right fun hn ↦ ?_
    have h0 := mem_parabolic_iff_forall_coeff_conjugate_eq_zero.mp hp y _ hn
    rw [h.conjugate_mapDomain, mul_comm, ← single_eq_C_mul_T] at h0
    simpa [hy] using h0
  · rintro (hn | rfl)
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hn
      refine mem_parabolic_of_eq
        (F := x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (Polynomial.C a * Polynomial.X ^ n)))) ?_
      rw [h.conjugate_mapDomain, mul_comm, hn, ofPolyPoint_def,
        mapValue_mapDomain_gaPointsMulEquiv_symm]
      simp
    · rw [ofAdd_zero, map_one, map_one]
      exact one_mem _

end Levi

section Character

variable {R H : Type u} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  {π : H →ₐc[R] MonoidAlgebra R X} {ψ : X →* Multiplicative ℤ}

/-- **Characters of `D(X)` extend to the dynamic parabolic subgroup.** Let `D(X)` be a closed
diagonalizable subgroup of `G`, let `ψ` be a cocharacter of `D(X)` and `λ = π.cocharacter ψ`.
Suppose that `D(X)` contains `Z_G(λ)`: the functions that vanish on `D(X)` vanish on `Z_G(λ)`. Then
every character `x` of `D(X)` is the restriction of a unique character of `P_G(λ)`. For a Borel
subgroup `B = P_G(λ)` with maximal torus `T = D(X)` this is `X(B) = X(T)`. -/
theorem existsUnique_groupLike_liftBialgHom_eq_single (hπ : Function.Surjective π)
    (hψ : ∀ h, π h = 0 → h ∈ Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ)) (x : X) :
    ∃! χ : GroupLike R (H ⧸ (Cocharacter.parabolicDefiningHopfIdeal (π.cocharacter ψ)).toIdeal),
      Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ)
        χ.val = MonoidAlgebra.single x 1 := by
  -- Restriction to `D(X)` is an isomorphism from `Z_G(λ)`.
  let r := Bialgebra.Quotient.liftBialgHom _ π (π.leviDefiningHopfIdeal_cocharacter_le_ker ψ)
  have hinj : Function.Injective r := Bialgebra.Quotient.liftBialgHom_injective _ π _ fun h hh ↦
    HopfIdeal.mem_toIdeal.mpr (hψ h (BialgHom.mem_ker_toAlgHom_toRingHom.mp hh))
  have hbij : Function.Bijective r := ⟨hinj, Bialgebra.Quotient.liftBialgHom_surjective _ π _ hπ⟩
  let e := BialgEquiv.ofBijective r hbij
  -- The characters of `P_G(λ)` are those of `Z_G(λ)`, compatibly with the restriction to `D(X)`.
  have hres (χ : GroupLike R
      (H ⧸ (Cocharacter.parabolicDefiningHopfIdeal (π.cocharacter ψ)).toIdeal)) :
      Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ)
        χ.val = r ((π.cocharacter ψ).parabolicCharacterEquivLevi χ).val := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective χ.val
    rw [parabolicCharacterEquivLevi_apply, val_mapGroupLike, ← ha, ← Ideal.Quotient.mkₐ_eq_mk R,
      CommHopfAlgCat.quotientMapOfLe_mk]
    simp [r]
  let χ₀ := e.symm.mapGroupLike (MonoidAlgebra.groupLikeOf R X x)
  have hχ₀ : r χ₀.val = MonoidAlgebra.single x 1 := by
    rw [← BialgEquiv.coe_ofBijective r hbij]
    simp [χ₀, e]
  refine ⟨(π.cocharacter ψ).parabolicCharacterEquivLevi.symm χ₀, ?_, fun χ hχ ↦ ?_⟩
  · simp only [hres, MulEquiv.apply_symm_apply, hχ₀]
  · rw [MulEquiv.eq_symm_apply]
    exact GroupLike.val_injective (hinj (by rw [← hres, hχ, hχ₀]))

end Character

section Limit

variable {R H : Type u} {X : Type w} [CommRing R] [IsSemisimpleRing R] [CommRing H]
  [HopfAlgebra R H] [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X} {ψ : X →* Multiplicative ℤ}

/-- Over a semisimple commutative ring, for instance a field, let the scheme-theoretic image of
`D(X)` contain `Z_G(λ)`, for `λ = π.cocharacter ψ`: the functions that vanish on `D(X)` vanish on
`Z_G(λ)`. Then the restriction to `P_G(-λ)` of the constant coefficient of conjugation by `-λ`
factors linearly through `π`: it is `δ ∘ π` for a linear map `δ` on `R[X]`. The map `δ` need not be
multiplicative, so this gives no factorization of the points of `P_G(-λ)`, or of their limits,
through `D(X)`. This is `Cocharacter.exists_comp_eq_comp_conjugationCoeff_zero` for `-λ`, where
`-λ` is written as the cocharacter of `ψ⁻¹`, and where `Z_G(-λ) = Z_G(λ)`. -/
theorem exists_comp_eq_mk_parabolic_comp_conjugationCoeff_zero
    (hψ : ∀ h, π h = 0 → h ∈ Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ)) :
    ∃ δ : MonoidAlgebra R X →ₗ[R]
        H ⧸ (Cocharacter.parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal,
      δ ∘ₗ π.toCoalgHom.toLinearMap =
        (Ideal.Quotient.mkₐ R
          (Cocharacter.parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal).toLinearMap ∘ₗ
            Cocharacter.conjugationCoeff (π.cocharacter ψ⁻¹) 0 := by
  refine Cocharacter.exists_comp_eq_comp_conjugationCoeff_zero (fun h hh ↦ ?_)
    (fun _ hh ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hh)
  rw [cocharacter_inv, Cocharacter.leviDefiningHopfIdeal_oppositeCocharacter]
  exact hψ h hh

end Limit

/-! ### Lie algebras -/

section Tangent

variable {R H : Type u} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] (π : H →ₐc[R] MonoidAlgebra R X)

/-- The weight-`n` space of the adjoint action of the cocharacter of `ψ` is the sum of the
`D(X)`-weight spaces of the characters `χ` with `⟨χ, ψ⟩ = n`. -/
theorem adjointWeightSpace_cocharacter (ψ : X →* Multiplicative ℤ) (n : ℤ) :
    Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp (π.cocharacter ψ))
        (Multiplicative.ofAdd n) =
      ⨆ (χ) (_ : DiagonalizableGroup.pairing χ ψ = n), Derivation.adjointWeightSpace π χ := by
  rw [toMultiplicativeBialgEquiv_comp_cocharacter,
    Derivation.adjointWeightSpace_mapDomainBialgHom_comp]
  refine iSup_congr fun χ ↦ iSup_congr_Prop ?_ fun _ ↦ rfl
  rw [Set.mem_preimage, Set.mem_singleton_iff, DiagonalizableGroup.pairing_def]
  exact ⟨fun h ↦ by rw [h, toAdd_ofAdd], fun h ↦ by rw [← h, ofAdd_toAdd]⟩

/-- For `n ≠ 0`, the cocharacter of `ψ` has no adjoint weight `n` exactly when no nontrivial
adjoint weight `χ` of `D(X)` has `⟨χ, ψ⟩ = n`. -/
theorem adjointWeightSpace_cocharacter_eq_bot_iff (ψ : X →* Multiplicative ℤ) {n : ℤ}
    (hn : n ≠ 0) :
    Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp (π.cocharacter ψ))
        (Multiplicative.ofAdd n) = ⊥ ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ ≠ n := by
  rw [adjointWeightSpace_cocharacter, iSup₂_eq_bot]
  refine ⟨fun h χ hχ hpair ↦ (Derivation.mem_nontrivialAdjointWeights.mp hχ).2 (h χ hpair),
    fun h χ hpair ↦ by_contra fun hne ↦
      h χ (Derivation.mem_nontrivialAdjointWeights.mpr ⟨?_, hne⟩) hpair⟩
  rintro rfl
  exact hn (by rw [← hpair, DiagonalizableGroup.pairing_one_left])

/-- The sum of the adjoint weight spaces of the cocharacter of `ψ` over the weights satisfying
`p` is the sum of the `D(X)`-weight spaces of the characters `χ` with `p ⟨χ, ψ⟩`. -/
theorem iSup_adjointWeightSpace_cocharacter (ψ : X →* Multiplicative ℤ) (p : ℤ → Prop) :
    ⨆ (n : ℤ) (_ : p n), Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp (π.cocharacter ψ))
        (Multiplicative.ofAdd n) =
      ⨆ (χ) (_ : p (DiagonalizableGroup.pairing χ ψ)), Derivation.adjointWeightSpace π χ := by
  simp_rw [adjointWeightSpace_eq_cocharacterWeightSpace, iSup_cocharacterWeightSpace_cocharacter,
    Derivation.adjointWeightSpace_eq_weightSpace]

/-- The Lie algebra of the dynamic parabolic subgroup of the cocharacter of `ψ` is the sum of the
`D(X)`-weight spaces of the characters `χ` with `⟨χ, ψ⟩ ≥ 0`. -/
theorem lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_toSubmodule
    (ψ : X →* Multiplicative ℤ) :
    ((Cocharacter.parabolicDefiningHopfIdeal (π.cocharacter ψ)).lieSubalgebra
        (B := R)).toSubmodule =
      (⨆ (χ) (_ : 0 ≤ DiagonalizableGroup.pairing χ ψ), Derivation.adjointWeightSpace π χ).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap := by
  rw [BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_toSubmodule,
    iSup_adjointWeightSpace_cocharacter π ψ (0 ≤ ·)]

/-- The Lie algebra of the dynamic unipotent subgroup of the cocharacter of `ψ` is the sum of the
`D(X)`-weight spaces of the characters `χ` with `⟨χ, ψ⟩ > 0`. -/
theorem lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule
    (ψ : X →* Multiplicative ℤ) :
    ((π.cocharacter ψ).unipotentDefiningHopfIdeal.lieSubalgebra (B := R)).toSubmodule =
      (⨆ (χ) (_ : 0 < DiagonalizableGroup.pairing χ ψ), Derivation.adjointWeightSpace π χ).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap := by
  rw [BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule,
    iSup_adjointWeightSpace_cocharacter π ψ (0 < ·)]

end Tangent

section LeviTangent

variable {R H : Type u} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] (π : H →ₐc[R] MonoidAlgebra R X)

/-- The Lie algebra of the dynamic Levi subgroup of the cocharacter of `ψ` is the sum of the
`D(X)`-weight spaces of the characters `χ` with `⟨χ, ψ⟩ = 0`. -/
theorem lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule
    (ψ : X →* Multiplicative ℤ) :
    ((Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ)).lieSubalgebra (B := R)).toSubmodule =
      (⨆ (χ) (_ : DiagonalizableGroup.pairing χ ψ = 0), Derivation.adjointWeightSpace π χ).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap := by
  -- Lift the character group of `𝔾ₘ` to the universe of `H`, where the Lie algebra of a
  -- centralizer is computed.
  let q : X →* ULift.{u} (Multiplicative ℤ) := MulEquiv.ulift.symm.toMonoidHom.comp ψ
  have hq : MonoidAlgebra.mapDomainBialgHom R q =
      (MonoidAlgebra.mapDomainBialgHom R MulEquiv.ulift.symm.toMonoidHom).comp
        (MonoidAlgebra.mapDomainBialgHom R ψ) :=
    MonoidAlgebra.mapDomainBialgHom_comp _ _
  have hψ : MonoidAlgebra.mapDomainBialgHom R ψ =
      (MonoidAlgebra.mapDomainBialgHom R MulEquiv.ulift.toMonoidHom).comp
        (MonoidAlgebra.mapDomainBialgHom R q) := by
    rw [← MonoidAlgebra.mapDomainBialgHom_comp]
    congr 1
  have hZ : BialgHom.centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R ψ).comp π) =
      BialgHom.centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R q).comp π) := by
    apply le_antisymm
    · rw [hψ, BialgHom.comp_assoc]
      exact BialgHom.centralizerHopfIdeal_comp_le _ _
    · rw [hq, BialgHom.comp_assoc]
      exact BialgHom.centralizerHopfIdeal_comp_le _ _
  rw [BialgHom.leviDefiningHopfIdeal_eq_centralizerHopfIdeal,
    toMultiplicativeBialgEquiv_comp_cocharacter, hZ,
    BialgHom.lieSubalgebra_centralizerHopfIdeal_mapDomainBialgHom_comp_toSubmodule]
  congr 1
  refine iSup_congr fun χ ↦ iSup_congr_Prop ?_ fun _ ↦ rfl
  rw [MonoidHom.mem_ker, DiagonalizableGroup.pairing_def]
  simp [q]

/-- **The Lie algebra of the centralizer of a regular cocharacter is the trivial weight space**: if
`⟨χ, ψ⟩ ≠ 0` for every nontrivial adjoint weight `χ`, then only the trivial character contributes to
the Lie algebra of the dynamic Levi subgroup. -/
theorem lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule_of_pairing_ne_zero
    {ψ : X →* Multiplicative ℤ}
    (hψ : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ ≠ 0) :
    ((Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ)).lieSubalgebra (B := R)).toSubmodule =
      (Derivation.adjointWeightSpace π 1).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap := by
  rw [lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule]
  refine congrArg _ (le_antisymm (iSup₂_le fun χ hχ ↦ ?_)
    (le_iSup₂_of_le 1 (DiagonalizableGroup.pairing_one_left ψ) le_rfl))
  by_cases hχ₁ : χ = 1
  · rw [hχ₁]
  · rw [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights hχ₁
      fun h ↦ hψ χ h hχ]
    exact bot_le

variable (ψ : X →* Multiplicative ℤ)
  [Module.Finite R (Bialgebra.CotangentSpace R
    (H ⧸ (Cocharacter.parabolicDefiningHopfIdeal (π.cocharacter ψ)).toIdeal))]
  [Module.Projective R (Bialgebra.CotangentSpace R
    (H ⧸ (Cocharacter.parabolicDefiningHopfIdeal (π.cocharacter ψ)).toIdeal))]

/-- **The nontrivial weights of `D(X)` on the Lie algebra of the dynamic parabolic subgroup** of the
cocharacter of `ψ` are the nontrivial adjoint weights `χ` of `G` with `⟨χ, ψ⟩ ≥ 0`. -/
theorem mem_nontrivialAdjointWeights_liftBialgHom_parabolicDefiningHopfIdeal_iff {χ : X} :
    χ ∈ Derivation.nontrivialAdjointWeights (Bialgebra.Quotient.liftBialgHom
        (Cocharacter.parabolicDefiningHopfIdeal (π.cocharacter ψ)).toIdeal π
        (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ)) ↔
      χ ∈ Derivation.nontrivialAdjointWeights π ∧ 0 ≤ DiagonalizableGroup.pairing χ ψ :=
  HopfIdeal.mem_nontrivialAdjointWeights_liftBialgHom_iff_of_lieSubalgebra_eq _ π _
    (π.lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_toSubmodule ψ)

end LeviTangent

section LeviWeights

variable {R H : Type u} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {π : H →ₐc[R] MonoidAlgebra R X}
  {ψ : X →* Multiplicative ℤ} {I : HopfIdeal R H}
  [Module.Finite R (Bialgebra.CotangentSpace R (H ⧸ I.toIdeal))]
  [Module.Projective R (Bialgebra.CotangentSpace R (H ⧸ I.toIdeal))]
  (hI : I = Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ))
  (hle : I.toIdeal ≤ RingHom.ker π.toAlgHom.toRingHom)
include hI

/-- **The nontrivial weights of `D(X)` on the Lie algebra of the centralizer of a cocharacter** `ψ`
of `D(X)` are the nontrivial adjoint weights `χ` of `G` with `⟨χ, ψ⟩ = 0`. The Hopf ideal `I` of the
centralizer is a variable, so that the statement applies to a subgroup that is only known to be
equal to the centralizer. -/
theorem mem_nontrivialAdjointWeights_liftBialgHom_iff_of_eq_leviDefiningHopfIdeal {χ : X} :
    χ ∈ Derivation.nontrivialAdjointWeights (Bialgebra.Quotient.liftBialgHom I.toIdeal π hle) ↔
      χ ∈ Derivation.nontrivialAdjointWeights π ∧ DiagonalizableGroup.pairing χ ψ = 0 :=
  HopfIdeal.mem_nontrivialAdjointWeights_liftBialgHom_iff_of_lieSubalgebra_eq I π hle
    (by rw [hI, lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule])

/-- The inclusion of the centralizer `Z_G(λ)` of the cocharacter of `ψ` in `G` identifies the weight
spaces of the two Lie algebras for the characters `χ` with `⟨χ, ψ⟩ = 0`. The Hopf ideal `I` of the
centralizer is a variable, as in
`BialgHom.mem_nontrivialAdjointWeights_liftBialgHom_iff_of_eq_leviDefiningHopfIdeal`. -/
theorem map_adjointWeightSpace_liftBialgHom_of_eq_leviDefiningHopfIdeal {χ : X}
    (hχ : DiagonalizableGroup.pairing χ ψ = 0) :
    (Derivation.adjointWeightSpace (Bialgebra.Quotient.liftBialgHom I.toIdeal π hle) χ).map
        (Derivation.dualCotangentMap (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)) =
      Derivation.adjointWeightSpace π χ := by
  rw [HopfIdeal.map_adjointWeightSpace_liftBialgHom, inf_eq_left, hI,
    lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule, ← Submodule.map_le_iff_le_comap]
  exact Submodule.map_mono (le_iSup₂_of_le χ hχ le_rfl)

end LeviWeights

/-! ### The Weyl group -/

section WeylGroup

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X}

/-- **The Weyl group in the centralizer of a cocharacter.** Let `D(X)` be a closed diagonalizable
subgroup of `G`, and let `ψ` be a cocharacter of `D(X)`. The Weyl group of `D(X)` in the centralizer
of `ψ` is the stabilizer of `ψ` in the Weyl group of `D(X)` in `G`. The Hopf ideal `I` of the
centralizer is a variable, as in
`BialgHom.mem_nontrivialAdjointWeights_liftBialgHom_iff_of_eq_leviDefiningHopfIdeal`. -/
theorem mem_weylGroup_liftBialgHom_iff_of_eq_leviDefiningHopfIdeal
    [ConnectedSpace (PrimeSpectrum R)] (hπ : Function.Surjective π) {ψ : X →* Multiplicative ℤ}
    {I : HopfIdeal R H} (hI : I = Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ))
    (hle : I.toIdeal ≤ RingHom.ker π.toAlgHom.toRingHom) {w : MulAut X} :
    w ∈ weylGroup (Bialgebra.Quotient.liftBialgHom I.toIdeal π hle)
        (Bialgebra.Quotient.liftBialgHom_surjective _ _ _ hπ) ↔
      w ∈ weylGroup π hπ ∧ ψ.comp w.toMonoidHom = ψ := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have hlevi (g : WithConv (H →ₐ[R] R)) :
      g ∈ Set.range (mapDomain (A := R) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)) ↔
        g ∈ Cocharacter.levi R (π.cocharacter ψ) := by
    rw [HopfIdeal.mem_range_mapDomain_mkBialgHom_iff,
      ← Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal _ (.of R R), ← hI,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  rw [mem_weylGroup_iff_exists_conjugatesBy_mapDomain _ _
      (Bialgebra.Quotient.mkBialgHom_surjective _), Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom,
    mem_weylGroup_iff_exists_conjugatesBy]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨_, hg⟩, cocharacter_injective hπ <| (hg.conjCocharacter_cocharacter ψ).symm.trans <|
      (conjCocharacter_eq_self_iff _ _).mpr ((hlevi _).mp ⟨g, rfl⟩)⟩
  · rintro ⟨⟨g, hg⟩, hw⟩
    obtain ⟨g, rfl⟩ := (hlevi g).mpr (hg.mem_levi hw)
    exact ⟨g, hg⟩

end WeylGroup

section Regular

/-- **Regular cocharacters exist**: a homomorphism from a split torus to an affine group whose
cotangent module is finite projective has a cocharacter `ψ` with `⟨χ, ψ⟩ ≠ 0` for every nontrivial
adjoint weight `χ`. -/
theorem exists_forall_nontrivialAdjointWeights_pairing_ne_zero
    {R : Type u} {H : Type v} {σ : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    (π : H →ₐc[R] MonoidAlgebra R (Multiplicative (σ →₀ ℤ))) :
    ∃ ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ,
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ ≠ 0 :=
  SplitTorus.exists_forall_pairing_ne_zero (Derivation.finite_nontrivialAdjointWeights π)
    fun h ↦ (Derivation.mem_nontrivialAdjointWeights.mp h).1 rfl

end Regular

end BialgHom

namespace TauCeti.SplitMaximalTorus

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}

/-- A chosen split maximal torus lies in the dynamic Levi subgroup of each of its
cocharacters. -/
theorem leviDefiningHopfIdeal_cocharacter_le_definingIdeal (T : SplitMaximalTorus R H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) ≤ T.definingIdeal :=
  fun _ hx ↦ (T.mem_definingIdeal _).mpr <| BialgHom.mem_ker_toAlgHom_toRingHom.mp <|
    BialgHom.leviDefiningHopfIdeal_cocharacter_le_ker _ ψ (HopfIdeal.mem_toIdeal.mpr hx)

/-- **The dynamic parabolic subgroup of a cocharacter of a split maximal torus commutes with base
change**: the base change of `P(ψ)` is the subgroup `P(ψ)` for the base-changed torus. -/
theorem baseChangeHopfIdeal_parabolicDefiningHopfIdeal_cocharacter (T : SplitMaximalTorus R H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) (S : Type u) [CommRing S]
    [Algebra R S] :
    CommHopfAlgCat.baseChangeHopfIdeal (K := S)
        (Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) =
      Cocharacter.parabolicDefiningHopfIdeal
        ((T.baseChange S).coordinateMap.hom.cocharacter ψ) := by
  rw [hom_baseChange_coordinateMap, BialgHom.cocharacter_monoidAlgebraBaseChange]
  exact Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal _

end TauCeti.SplitMaximalTorus
