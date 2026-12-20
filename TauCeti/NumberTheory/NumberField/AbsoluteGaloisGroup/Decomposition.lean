/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.RingTheory.Frobenius
public import TauCeti.RingTheory.Ideal.WildInertia

/-!
# Decomposition and inertia groups in the absolute Galois group of a field

Let `F` be a field, `F^alg = AlgebraicClosure F`, `G_F = Field.absoluteGaloisGroup F`, and let
`O = integralClosure (𝓞 F) F^alg` be the integral closure of the ring of integers of `F` in `F^alg`.
For a number field `F` this is the ring of all algebraic integers in `F^alg`, and its maximal ideals
are the primes of `F^alg` above the finite places of `F`. Each `σ ∈ G_F` restricts to an
`𝓞 F`-algebra automorphism `toIntegralClosure F σ` of `O`; this is Mathlib's action of a group on
an integral closure, which makes `O` a `G_F`-ring. For an ideal `Q` of `O` this file names

* the **decomposition group** `D_Q = {σ | σ • Q = Q}`, Mathlib's `MulAction.stabilizer`;
* the **inertia group** `I_Q = {σ | ∀ x ∈ O, σ x - x ∈ Q}`, Mathlib's `Ideal.inertia`;
* the **wild inertia group** `P_Q`, `Ideal.wildInertia`: the `σ` such that every `x ∈ O` has
  `s ∈ 1 + Q` and `q ∈ Q` with `s (σ x - x) = q x`; for a maximal ideal `Q` these are the `σ` such
  that for every nonzero `x ∈ O` the ratio `σ(x)/x` lies in the localization `O_Q` and is `≡ 1`
  modulo its maximal ideal;
* the predicate `IsArithFrobAtIntegralPrime σ Q`, that `σ x ≡ x ^ q mod Q` for all `x ∈ O`, where
  `q = Nat.card (𝓞 F ⧸ Q.under (𝓞 F))`; it is Mathlib's `IsArithFrobAt` for the action of `σ`, that
  is `AlgHom.IsArithFrobAt` for `toIntegralClosure F σ`. When the residue ring `𝓞 F ⧸ Q.under (𝓞 F)`
  is a finite field, `q` is its order and this is the usual arithmetic Frobenius. When that residue
  ring is infinite, `Nat.card` is `0`, and the congruence `σ x ≡ 1 mod Q` holds only if `Q = ⊤`;
  so at a proper ideal with infinite residue ring no `σ` satisfies the predicate.

All four are reducible, so Mathlib's and Tau Ceti's API for stabilizers, inertia subgroups and
Frobenius elements applies to them directly: `MulAction.stabilizer_smul_eq_stabilizer_map_conj`,
`Ideal.inertia_smul` and `Ideal.wildInertia_smul` give `D_{τQ} = τ D_Q τ⁻¹` and its analogues,
`Ideal.wildInertia_le_inertia` and `Ideal.inertia_le_stabilizer` give `P_Q ≤ I_Q ≤ D_Q`, `I_Q` and
`P_Q` are normal in `D_Q` (Mathlib's instance for `Q.inertia D_Q` and
`Ideal.normal_wildInertia_stabilizer`, transported along `AddSubgroup.subgroupOf_inertia` and
`Ideal.subgroupOf_wildInertia`), `IsArithFrobAt.mem_stabilizer_of_isIntegral` puts the Frobenius
elements at `Q` in `D_Q`, `IsArithFrobAt.iff_mul_inv_mem_inertia` says that, given one Frobenius
element at `Q`, the Frobenius elements at `Q` are exactly its coset of `I_Q`, and
`IsArithFrobAt.conj` moves them to `τ • Q`. Existence of a Frobenius element at `Q` is not proved
here.

At a maximal ideal `Q` above a finite place of a number field, `P_Q` is the inverse limit of the
first lower ramification groups of the finite Galois subextensions at the primes below `Q`
(Serre, *Corps locaux*, IV §2, Proposition 6 and its corollaries, which characterise `G_1` by
`σ(x)/x ≡ 1` modulo the maximal ideal); it is the largest closed normal pro-`p` subgroup of `I_Q`.

## Main definitions

* `TauCeti.GaloisRep.toIntegralClosure F σ`: the action of `σ ∈ G_F` on `O`.
* `TauCeti.GaloisRep.instMulSemiringActionIntegralClosure`: the resulting action of `G_F` on `O`.
* `TauCeti.GaloisRep.decompositionGroup F Q`, `TauCeti.GaloisRep.inertiaGroup F Q` and
  `TauCeti.GaloisRep.wildInertiaGroup F Q`: `D_Q`, `I_Q` and `P_Q` as subgroups of `G_F`.
* `TauCeti.GaloisRep.IsArithFrobAtIntegralPrime σ Q`: `σ` is an arithmetic Frobenius at `Q`.

## Main results

* `TauCeti.GaloisRep.toAlgHom_toIntegralClosure`: `toIntegralClosure F σ` is the action of `σ`.
* `TauCeti.GaloisRep.inertiaGroup_def`: `I_Q` is `AddSubgroup.inertia Q.toAddSubgroup G_F`.
* `TauCeti.GaloisRep.isArithFrobAtIntegralPrime_iff`: the Frobenius predicate is
  `AlgHom.IsArithFrobAt` for `toIntegralClosure F σ`.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, 1973, 3.12.
* J.-P. Serre, *Corps locaux*, Chapter IV, §2.
* J. Neukirch, *Algebraic Number Theory*, Chapter I, §9.
-/

public section

noncomputable section

open NumberField Pointwise

namespace TauCeti.GaloisRep

variable (F : Type*) [Field F]

/-- The automorphism of the integral closure `O` of `𝓞 F` in `F^alg` induced by `σ ∈ G_F`: Mathlib's
`AlgEquiv.mapIntegralClosure` of `σ`, viewed as an `𝓞 F`-algebra automorphism of `F^alg`. -/
def toIntegralClosure (σ : Field.absoluteGaloisGroup F) :
    integralClosure (𝓞 F) (AlgebraicClosure F) ≃ₐ[𝓞 F]
      integralClosure (𝓞 F) (AlgebraicClosure F) :=
  ((σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F).restrictScalars (𝓞 F)).mapIntegralClosure

variable {F}

/-- `toIntegralClosure F σ` acts on `O` as `σ` acts on `F^alg`. -/
@[simp]
theorem coe_toIntegralClosure_apply (σ : Field.absoluteGaloisGroup F)
    (x : integralClosure (𝓞 F) (AlgebraicClosure F)) :
    (toIntegralClosure F σ x : AlgebraicClosure F) =
      DFunLike.coe (F := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) σ
        (x : AlgebraicClosure F) := by
  rw [toIntegralClosure, AlgEquiv.coe_mapIntegralClosure]
  exact AlgEquiv.restrictScalars_apply _ _ _

/-- The action of `G_F` on the integral closure `O` of `𝓞 F` in `F^alg`, by
`σ • x = toIntegralClosure F σ x`: Mathlib's action of a group on an integral closure, for the
action of `G_F` on `F^alg` by evaluation. -/
instance instMulSemiringActionIntegralClosure :
    MulSemiringAction (Field.absoluteGaloisGroup F)
      (integralClosure (𝓞 F) (AlgebraicClosure F)) :=
  instMulSemiringActionSubtypeMemSubalgebraIntegralClosure
    (G := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)

/-- The action of `G_F` on `O` is through `toIntegralClosure`. -/
theorem integralClosure_smul_def (σ : Field.absoluteGaloisGroup F)
    (x : integralClosure (𝓞 F) (AlgebraicClosure F)) :
    σ • x = toIntegralClosure F σ x :=
  Subtype.ext <| (integralClosure.coe_smul (G := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    σ x).trans (coe_toIntegralClosure_apply σ x).symm

/-- `G_F` acts on `O` by `𝓞 F`-algebra automorphisms. -/
instance instSMulCommClassIntegralClosure :
    SMulCommClass (Field.absoluteGaloisGroup F) (𝓞 F)
      (integralClosure (𝓞 F) (AlgebraicClosure F)) :=
  inferInstanceAs (SMulCommClass (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F)
    (integralClosure (𝓞 F) (AlgebraicClosure F)))

/-- The action of `G_F` on `O` is the restriction of its action on `F^alg`. -/
@[simp]
theorem coe_smul_integralClosure (σ : Field.absoluteGaloisGroup F)
    (x : integralClosure (𝓞 F) (AlgebraicClosure F)) :
    ((σ • x : integralClosure (𝓞 F) (AlgebraicClosure F)) : AlgebraicClosure F) =
      DFunLike.coe (F := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) σ
        (x : AlgebraicClosure F) := by
  rw [integralClosure_smul_def, coe_toIntegralClosure_apply]

/-- An element of `O` is fixed by `σ ∈ G_F` exactly when its image in `F^alg` is. -/
theorem smul_integralClosure_eq_iff (σ : Field.absoluteGaloisGroup F)
    (x : integralClosure (𝓞 F) (AlgebraicClosure F)) :
    σ • x = x ↔ DFunLike.coe (F := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) σ
      (x : AlgebraicClosure F) = x := by
  rw [← coe_smul_integralClosure, Subtype.ext_iff]

/-- `toIntegralClosure F σ` is the `𝓞 F`-algebra automorphism by which `σ` acts on `O`. -/
theorem toIntegralClosure_eq_toAlgEquiv (σ : Field.absoluteGaloisGroup F) :
    toIntegralClosure F σ = MulSemiringAction.toAlgEquiv (𝓞 F)
      (integralClosure (𝓞 F) (AlgebraicClosure F)) σ :=
  AlgEquiv.ext fun x ↦ by rw [MulSemiringAction.toAlgEquiv_apply, integralClosure_smul_def]

/-- The `𝓞 F`-algebra map underlying `toIntegralClosure F σ` is the action of `σ` on `O`. -/
theorem toAlgHom_toIntegralClosure (σ : Field.absoluteGaloisGroup F) :
    (toIntegralClosure F σ).toAlgHom =
      MulSemiringAction.toAlgHom (𝓞 F) (integralClosure (𝓞 F) (AlgebraicClosure F)) σ :=
  AlgHom.ext fun x ↦ by
    rw [AlgEquiv.toAlgHom_apply, MulSemiringAction.toAlgHom_apply, integralClosure_smul_def]

/-! ### Decomposition, inertia and wild inertia groups -/

variable (F) (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)))

/-- The **decomposition group** `D_Q` of an ideal `Q` of the integral closure `O` of `𝓞 F` in
`F^alg`: the `σ ∈ G_F` with `σ • Q = Q`, Mathlib's `MulAction.stabilizer`. -/
abbrev decompositionGroup : Subgroup (Field.absoluteGaloisGroup F) :=
  MulAction.stabilizer (Field.absoluteGaloisGroup F) Q

/-- The **inertia group** `I_Q` of an ideal `Q` of `O`: the `σ ∈ G_F` with `σ x - x ∈ Q` for every
`x ∈ O`, Mathlib's `Ideal.inertia`. -/
abbrev inertiaGroup : Subgroup (Field.absoluteGaloisGroup F) :=
  Q.inertia (Field.absoluteGaloisGroup F)

/-- `I_Q` is Mathlib's inertia subgroup of `Q` viewed as an additive subgroup; the carriers agree
definitionally. -/
theorem inertiaGroup_def :
    inertiaGroup F Q = Q.toAddSubgroup.inertia (Field.absoluteGaloisGroup F) :=
  rfl

/-- The **wild inertia group** `P_Q` of an ideal `Q` of `O`, `Ideal.wildInertia`: the `σ ∈ G_F` such
that every `x ∈ O` has `s ∈ 1 + Q` and `q ∈ Q` with `s (σ x - x) = q x`. For a maximal ideal `Q`,
these are the `σ` such that for every nonzero `x ∈ O` the ratio `σ(x)/x` lies in `O_Q` and is `≡ 1`
modulo its maximal ideal; above a finite place of a number field this is the largest closed normal
pro-`p` subgroup of `I_Q`. -/
abbrev wildInertiaGroup : Subgroup (Field.absoluteGaloisGroup F) :=
  Q.wildInertia (Field.absoluteGaloisGroup F)

/-! ### Arithmetic Frobenius elements -/

variable {F} in
/-- `σ ∈ G_F` is an **arithmetic Frobenius** at an ideal `Q` of `O` if `σ x ≡ x ^ q mod Q` for all
`x ∈ O`, where `q = Nat.card (𝓞 F ⧸ Q.under (𝓞 F))`: Mathlib's `IsArithFrobAt` for the action of
`σ` on `O`, that is `AlgHom.IsArithFrobAt` for `toIntegralClosure F σ`
(`TauCeti.GaloisRep.isArithFrobAtIntegralPrime_iff`). When `𝓞 F ⧸ Q.under (𝓞 F)` is a finite
field, `q` is its order; when it is infinite, `q = 0` and the predicate holds only for `Q = ⊤`. -/
abbrev IsArithFrobAtIntegralPrime (σ : Field.absoluteGaloisGroup F)
    (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) : Prop :=
  IsArithFrobAt (𝓞 F) σ Q

variable {F Q}

/-- `IsArithFrobAtIntegralPrime σ Q` is Mathlib's `AlgHom.IsArithFrobAt` for
`toIntegralClosure F σ`. -/
theorem isArithFrobAtIntegralPrime_iff {σ : Field.absoluteGaloisGroup F} :
    IsArithFrobAtIntegralPrime σ Q ↔ (toIntegralClosure F σ).toAlgHom.IsArithFrobAt Q := by
  rw [toAlgHom_toIntegralClosure]

/-- The inertia group `I_Q` viewed inside the decomposition group `D_Q` is a normal subgroup. -/
instance instNormalInertiaGroupSubgroupOfDecompositionGroup :
    ((inertiaGroup F Q).subgroupOf (decompositionGroup F Q)).Normal := by
  constructor
  intro ⟨n, hnD⟩ hn ⟨g, hgD⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  have hmem : g * n * g⁻¹ ∈ (inertiaGroup F Q).map (MulAut.conj g) :=
    ⟨n, hn, by simp [MulAut.conj_apply]⟩
  rwa [← Ideal.inertia_smul, MulAction.mem_stabilizer_iff.mp hgD] at hmem

/-! ### Transport by ring automorphisms of `F^alg` -/

private theorem mem_integralClosure_map_ringEquiv {E : Type*} [Field E]
    (e : AlgebraicClosure E ≃+* AlgebraicClosure E) {x : AlgebraicClosure E}
    (hx : x ∈ integralClosure (𝓞 E) (AlgebraicClosure E)) :
    e x ∈ integralClosure (𝓞 E) (AlgebraicClosure E) := by
  rw [mem_integralClosure_iff] at hx ⊢
  exact ((isIntegral_trans (R := ℤ) _ hx).map e.toRingHom.toIntAlgHom).tower_top

/-- A ring automorphism `c` of `E^alg` restricts to a ring automorphism of the integral closure of
`𝓞 E` in `E^alg`. -/
def integralClosureRingEquiv {E : Type*} [Field E]
    (c : AlgebraicClosure E ≃+* AlgebraicClosure E) :
    integralClosure (𝓞 E) (AlgebraicClosure E) ≃+*
      integralClosure (𝓞 E) (AlgebraicClosure E) :=
  c.restrict (integralClosure (𝓞 E) (AlgebraicClosure E))
    (integralClosure (𝓞 E) (AlgebraicClosure E)) fun x ↦
    ⟨mem_integralClosure_map_ringEquiv c, fun hx ↦ by
      simpa only [RingEquiv.symm_apply_apply] using mem_integralClosure_map_ringEquiv c.symm hx⟩

/-- `integralClosureRingEquiv c` acts on `integralClosure (𝓞 E) E^alg` as `c` acts on `E^alg`. -/
@[simp]
theorem coe_integralClosureRingEquiv {E : Type*} [Field E]
    (c : AlgebraicClosure E ≃+* AlgebraicClosure E)
    (x : integralClosure (𝓞 E) (AlgebraicClosure E)) :
    ((integralClosureRingEquiv c x : integralClosure (𝓞 E) (AlgebraicClosure E)) :
      AlgebraicClosure E) = c x :=
  RingEquiv.restrict_apply_coe c _ _ _ x

/-- The inverse of `integralClosureRingEquiv c` is `integralClosureRingEquiv c.symm`. -/
@[simp]
theorem integralClosureRingEquiv_symm {E : Type*} [Field E]
    (c : AlgebraicClosure E ≃+* AlgebraicClosure E) :
    (integralClosureRingEquiv c).symm = integralClosureRingEquiv c.symm := by
  ext x
  apply c.injective
  rw [← coe_integralClosureRingEquiv c, RingEquiv.apply_symm_apply,
    coe_integralClosureRingEquiv c.symm, RingEquiv.apply_symm_apply]

/-- `integralClosureRingEquiv` sends the identity automorphism to the identity. -/
@[simp]
theorem integralClosureRingEquiv_refl (E : Type*) [Field E] :
    integralClosureRingEquiv (RingEquiv.refl (AlgebraicClosure E)) = RingEquiv.refl _ := by
  ext x
  exact coe_integralClosureRingEquiv _ x

/-- `integralClosureRingEquiv` respects composition of ring automorphisms. -/
@[simp]
theorem integralClosureRingEquiv_trans {E : Type*} [Field E]
    (c₁ c₂ : AlgebraicClosure E ≃+* AlgebraicClosure E) :
    integralClosureRingEquiv (c₁.trans c₂) =
      (integralClosureRingEquiv c₁).trans (integralClosureRingEquiv c₂) := by
  ext x
  simp

/-- Pulling back `Q.map (integralClosureRingEquiv c)` to `𝓞 E` gives the image of `Q.under (𝓞 E)`
under `RingOfIntegers.mapRingEquiv τ`. -/
theorem under_map_integralClosureRingEquiv {E : Type*} [Field E]
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E} {τ : E ≃+* E}
    (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (τ x))
    (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) :
    (Q.map (integralClosureRingEquiv c).toRingHom).under (𝓞 E) =
      (Q.under (𝓞 E)).map (RingOfIntegers.mapRingEquiv τ : 𝓞 E →+* 𝓞 E) := by
  set cO := integralClosureRingEquiv c
  have hc_int (b : 𝓞 E) :
      cO (algebraMap (𝓞 E) (integralClosure (𝓞 E) (AlgebraicClosure E)) b) =
        algebraMap (𝓞 E) (integralClosure (𝓞 E) (AlgebraicClosure E))
          (RingOfIntegers.mapRingEquiv τ b) := by
    apply Subtype.ext
    rw [coe_integralClosureRingEquiv, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
      IsScalarTower.algebraMap_apply (𝓞 E) E (AlgebraicClosure E),
      IsScalarTower.algebraMap_apply (𝓞 E) E (AlgebraicClosure E),
      ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap, hc,
      RingOfIntegers.mapRingEquiv_apply]
  ext y
  obtain ⟨x, rfl⟩ := (RingOfIntegers.mapRingEquiv τ).surjective y
  rw [Ideal.apply_mem_of_equiv_iff, Ideal.mem_under, Ideal.mem_under, ← hc_int,
    RingEquiv.toRingHom_eq_coe, Ideal.apply_mem_of_equiv_iff]

/-- **Arithmetic Frobenius transports along a ring automorphism.** Let `c` be a ring automorphism of
`E^alg` restricting to `τ : E ≃+* E`, `Q` an ideal of `integralClosure (𝓞 E) E^alg`, and `Q'` the
image of `Q` under `c`. Then `τ.algAutCongr c hc φ` is an arithmetic Frobenius at `Q'` whenever
`φ` is an arithmetic Frobenius at `Q`. -/
theorem IsArithFrobAtIntegralPrime.algAutCongr {E : Type*} [Field E]
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E} {τ : E ≃+* E}
    (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (τ x))
    {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))}
    {φ : Field.absoluteGaloisGroup E} (hφ : IsArithFrobAtIntegralPrime φ Q) :
    IsArithFrobAtIntegralPrime (τ.algAutCongr c hc φ)
      (Q.map (integralClosureRingEquiv c).toRingHom) := by
  set cO := integralClosureRingEquiv c
  set Q' := Q.map cO.toRingHom
  have hcard : Nat.card (𝓞 E ⧸ Q'.under (𝓞 E)) = Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) := by
    rw [under_map_integralClosureRingEquiv hc Q]
    exact Nat.card_congr
      (Ideal.quotientEquiv (Q.under (𝓞 E)) _ (RingOfIntegers.mapRingEquiv τ) rfl).symm.toEquiv
  let φe : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := φ
  intro y
  obtain ⟨x, rfl⟩ := cO.surjective y
  have hsmul : MulSemiringAction.toAlgHom (𝓞 E) (integralClosure (𝓞 E) (AlgebraicClosure E))
      (τ.algAutCongr c hc φe) (cO x) = cO (MulSemiringAction.toAlgHom (𝓞 E)
        (integralClosure (𝓞 E) (AlgebraicClosure E)) φe x) := by
    apply Subtype.ext
    rw [MulSemiringAction.toAlgHom_apply, integralClosure.coe_smul, AlgEquiv.smul_def,
      coe_integralClosureRingEquiv, coe_integralClosureRingEquiv, MulSemiringAction.toAlgHom_apply,
      integralClosure.coe_smul, AlgEquiv.smul_def]
    exact (τ.semiconj_algAutCongr c hc φe x.val).symm
  rw [hcard]
  have hmem : cO (MulSemiringAction.toAlgHom (𝓞 E) (integralClosure (𝓞 E) (AlgebraicClosure E))
      φe x - x ^ Nat.card (𝓞 E ⧸ Q.under (𝓞 E))) ∈ Q' :=
    Ideal.mem_map_of_mem cO.toRingHom (hφ x)
  rw [map_sub, map_pow, ← hsmul] at hmem
  exact hmem

end TauCeti.GaloisRep
