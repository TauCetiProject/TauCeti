/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AutomorphyFactor.Map
public import TauCeti.GroupTheory.GroupAction.Effective

/-!
# Descent of automorphy factors through a group quotient

Let `q : G →* Q` be surjective, with compatible actions on `X`. A factor for
`G` descends to `Q` precisely when every element of the kernel acts trivially in every
fibre. This applies in particular to the faithful quotient of the base action. The kernel
can be infinite, as happens for central units acting on a Hilbert modular domain.

The construction preserves the actual functions of the base variable, so conditions such
as holomorphy pass to the quotient. It commutes with changes of frame and leaves the
submodule of equivariant functions unchanged. Point stabilizers in the faithful quotient
can still obstruct descent to a coarse space.

For the central action on automorphic coefficients see J. S. Milne, *Canonical models of
(mixed) Shimura varieties and automorphic vector bundles*, III §8.
-/

public section

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

section Descent

variable {G Q X H : Type*} [Group G] [Monoid Q] [MulAction G X] [Monoid H]
  (J : AutomorphyFactor G X H) (q : G →* Q)

/-- The factor is constant on the fibres of a homomorphism exactly when it is
trivial on the kernel. No action of the target monoid is needed for this test. -/
theorem factorsThrough_iff :
    Function.FactorsThrough J q ↔ ∀ g ∈ q.ker, ∀ x, J g x = 1 := by
  constructor
  · intro h g hg x
    rw [h ((MonoidHom.mem_ker.mp hg).trans (_root_.map_one q).symm), J.map_one]
  · intro h a b hab
    have hk : a * b⁻¹ ∈ q.ker := by
      simpa only [div_eq_mul_inv] using q.div_mem_ker_iff.mpr hab
    funext x
    simpa only [mul_assoc, inv_mul_cancel, mul_one, h _ hk, one_mul] using J.map_mul (a * b⁻¹) b x

variable [MulAction Q X] (hq : Function.Surjective q) (hact : ∀ g (x : X), q g • x = g • x)
  (hker : ∀ g ∈ q.ker, ∀ x, J g x = 1)

/-- The factor on the quotient, with the same fibre map as any lift of a group element. -/
noncomputable def descend : AutomorphyFactor Q X H where
  toFun := Function.extend q J 1
  map_one' x := by
    rw [← _root_.map_one q, ((J.factorsThrough_iff q).2 hker).extend_apply, J.map_one]
  map_mul' := by
    rw [hq.forall₂]
    intro g h x
    simp only [← _root_.map_mul, ((J.factorsThrough_iff q).2 hker).extend_apply,
      J.map_mul, hact]

@[simp]
theorem descend_apply (g : G) : J.descend q hq hact hker (q g) = J g :=
  ((J.factorsThrough_iff q).2 hker).extend_apply 1 g

@[simp]
theorem comap_descend :
    (J.descend q hq hact hker).comap q id (fun g x ↦ (hact g x).symm) = J :=
  ext fun g _ ↦ by rw [comap_apply, descend_apply, id_eq]

@[simp]
theorem descend_comap (K : AutomorphyFactor Q X H)
    (h : ∀ g ∈ q.ker, ∀ x, K.comap q id (fun g x ↦ (hact g x).symm) g x = 1) :
    (K.comap q id (fun g x ↦ (hact g x).symm)).descend q hq hact h = K :=
  comap_injective q id (fun g x ↦ (hact g x).symm) hq Function.surjective_id
    (comap_descend _ _ _ _ _)

include hq in
/-- **Descent criterion.** A unique factor on the quotient induces the given factor
if and only if the kernel acts trivially on every fibre. -/
theorem existsUnique_comap_eq_iff :
    (∃! K : AutomorphyFactor Q X H, K.comap q id (fun g x ↦ (hact g x).symm) = J) ↔
      ∀ g ∈ q.ker, ∀ x, J g x = 1 := by
  rw [(comap_injective (H := H) q id (fun g x ↦ (hact g x).symm) hq
    Function.surjective_id).existsUnique_iff_exists]
  refine ⟨fun ⟨K, hK⟩ g hg x ↦ ?_, fun h ↦ ⟨J.descend q hq hact h, J.comap_descend q hq hact h⟩⟩
  rw [← hK, comap_apply, MonoidHom.mem_ker.mp hg, K.map_one]

/-- A condition on the function of the base variable, such as continuity or holomorphy,
holds for the descended factor exactly when it holds upstairs. -/
theorem forall_descend_iff (P : (X → H) → Prop) :
    (∀ a, P (J.descend q hq hact hker a)) ↔ ∀ g, P (J g) := by
  simp only [hq.forall, descend_apply]

@[simp]
theorem sections_descend (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V]
    [DistribMulAction H V] [SMulCommClass H R V] :
    (J.descend q hq hact hker).sections R V = J.sections R V := by
  rw [← sections_comap _ q hact hq, comap_descend]

/-- Applying a homomorphism to the fibre operators commutes with descent. -/
@[simp]
theorem map_descend {H' : Type*} [Monoid H'] (φ : H →* H') :
    (J.descend q hq hact hker).map φ =
      (J.map φ).descend q hq hact (fun g hg x ↦ by simp [hker g hg]) := by
  apply ext
  rw [hq.forall]
  simp

@[simp]
theorem descend_one :
    (1 : AutomorphyFactor G X H).descend q hq hact (fun _ _ _ ↦ rfl) = 1 := by
  apply comap_injective q id (fun g x ↦ (hact g x).symm) hq Function.surjective_id
  simp only [comap_descend, one_comap]

@[simp]
theorem descend_mul {C : Type*} [CommMonoid C] (J K : AutomorphyFactor G X C)
    (hJ : ∀ g ∈ q.ker, ∀ x, J g x = 1) (hK : ∀ g ∈ q.ker, ∀ x, K g x = 1) :
    (J * K).descend q hq hact (fun g hg x ↦ by simp [hJ g hg, hK g hg]) =
      J.descend q hq hact hJ * K.descend q hq hact hK := by
  apply comap_injective q id (fun g x ↦ (hact g x).symm) hq Function.surjective_id
  simp only [mul_comap, comap_descend]

@[simp]
theorem descend_pow {C : Type*} [CommMonoid C] (J : AutomorphyFactor G X C)
    (hJ : ∀ g ∈ q.ker, ∀ x, J g x = 1) (n : ℕ) :
    (J ^ n).descend q hq hact (fun g hg x ↦ by simp [hJ g hg]) =
      J.descend q hq hact hJ ^ n := by
  apply comap_injective q id (fun g x ↦ (hact g x).symm) hq Function.surjective_id
  simp only [pow_comap, comap_descend]

@[simp]
theorem descend_inv {C : Type*} [CommGroup C] (J : AutomorphyFactor G X C)
    (hJ : ∀ g ∈ q.ker, ∀ x, J g x = 1) :
    (J⁻¹).descend q hq hact (fun g hg x ↦ by simp [hJ g hg]) =
      (J.descend q hq hact hJ)⁻¹ := by
  apply comap_injective q id (fun g x ↦ (hact g x).symm) hq Function.surjective_id
  simp only [inv_comap, comap_descend]

@[simp]
theorem descend_div {C : Type*} [CommGroup C] (J K : AutomorphyFactor G X C)
    (hJ : ∀ g ∈ q.ker, ∀ x, J g x = 1) (hK : ∀ g ∈ q.ker, ∀ x, K g x = 1) :
    (J / K).descend q hq hact (fun g hg x ↦ by simp [hJ g hg, hK g hg]) =
      J.descend q hq hact hJ / K.descend q hq hact hK := by
  apply comap_injective q id (fun g x ↦ (hact g x).symm) hq Function.surjective_id
  simp only [div_comap, comap_descend]

@[simp]
theorem descend_zpow {C : Type*} [CommGroup C] (J : AutomorphyFactor G X C)
    (hJ : ∀ g ∈ q.ker, ∀ x, J g x = 1) (k : ℤ) :
    (J ^ k).descend q hq hact (fun g hg x ↦ by simp [hJ g hg]) =
      J.descend q hq hact hJ ^ k := by
  apply comap_injective q id (fun g x ↦ (hact g x).symm) hq Function.surjective_id
  simp only [zpow_comap, comap_descend]

end Descent

section Frame

variable {G Q X H : Type*} [Group G] [Monoid Q] [MulAction G X] [MulAction Q X] [Group H]
  (J : AutomorphyFactor G X H) (q : G →* Q) (hact : ∀ g (x : X), q g • x = g • x)

/-- The same frame change works on the descended coefficient. -/
@[simp]
theorem changeFrame_descend (hq : Function.Surjective q) (hker : ∀ g ∈ q.ker, ∀ x, J g x = 1)
    (u : X → H) :
    (J.descend q hq hact hker).changeFrame u =
      (J.changeFrame u).descend q hq hact
        (fun g hg x ↦ (J.changeFrame_eq_one_iff_of_smul_eq u
          (by rw [← hact, MonoidHom.mem_ker.mp hg, one_smul])).2 (hker g hg x)) := by
  apply ext
  rw [hq.forall]
  simp [hact]

end Frame

open _root_.MulAction

/-- A factor comes from the faithful quotient if and only if every element fixing all
base points acts trivially on every fibre. This test does not require a free action. -/
theorem existsUnique_comap_quotientKerToPermHom_iff {G X H : Type*} [Group G] [MulAction G X]
    [Monoid H] (J : AutomorphyFactor G X H) :
    (∃! K : AutomorphyFactor (G ⧸ (toPermHom G X).ker) X H,
      K.comap (QuotientGroup.mk' _) id
        (fun g x ↦ (quotientKerToPermHom_mk_smul G X g x).symm) = J) ↔
        ∀ g : G, (∀ x : X, g • x = x) → ∀ x, J g x = 1 := by
  rw [J.existsUnique_comap_eq_iff (QuotientGroup.mk' (toPermHom G X).ker)
    QuotientGroup.mk_surjective (quotientKerToPermHom_mk_smul G X), QuotientGroup.ker_mk']
  simp only [mem_ker_toPermHom_iff]

end TauCeti.AutomorphicBundles.AutomorphyFactor
