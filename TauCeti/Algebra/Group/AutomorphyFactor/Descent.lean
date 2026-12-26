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

Let `q : G →* Q` be surjective, with both groups acting compatibly on `X`. A factor for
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

section Comap

variable {G Q X H : Type*} [Monoid G] [Monoid Q] [MulAction G X] [MulAction Q X] [Monoid H]
  (K : AutomorphyFactor Q X H) (q : G →* Q) (hact : ∀ g (x : X), q g • x = g • x)

/-- Restrict an automorphy factor along a homomorphism compatible with the base actions. -/
def comap : AutomorphyFactor G X H where
  toFun g := K (q g)
  map_one' x := by simp
  map_mul' g h x := by simp [hact]

@[simp]
theorem comap_apply (g : G) : K.comap q hact g = K (q g) := (rfl)

/-- A factor is the restriction of a specified factor exactly when their values agree
on lifts. -/
theorem comap_eq_iff {J : AutomorphyFactor G X H} :
    K.comap q hact = J ↔ ∀ g x, K (q g) x = J g x := by
  constructor
  · rintro rfl g x
    rw [comap_apply]
  · exact fun h ↦ ext fun g x ↦ by rw [comap_apply, h]

@[simp]
theorem comap_id : K.comap (MonoidHom.id Q) (fun _ _ ↦ rfl) = K :=
  ext fun _ _ ↦ rfl

@[simp]
theorem comap_comap {L : Type*} [Monoid L] [MulAction L X] (p : L →* G)
    (hp : ∀ l (x : X), p l • x = l • x) :
    (K.comap q hact).comap p hp =
      K.comap (q.comp p) (fun l x ↦ (hact (p l) x).trans (hp l x)) :=
  ext fun _ _ ↦ rfl

/-- Restriction along a surjection detects equality of factors. -/
theorem comap_injective (hq : Function.Surjective q) :
    Function.Injective (fun K : AutomorphyFactor Q X H ↦ K.comap q hact) := by
  intro K K' h
  apply ext
  rw [hq.forall]
  intro g x
  simpa only [comap_apply] using congrArg (fun J : AutomorphyFactor G X H ↦ J g x) h

/-- Restriction along a surjection does not change the transformation law on functions. -/
theorem sections_comap (hq : Function.Surjective q) (R V : Type*) [Semiring R]
    [AddCommMonoid V] [Module R V] [DistribMulAction H V] [SMulCommClass H R V] :
    (K.comap q hact).sections R V = K.sections R V := by
  ext f
  simp only [mem_sections_iff, hq.forall, comap_apply, hact]

end Comap

section Descent

variable {G Q X H : Type*} [Group G] [Group Q] [MulAction G X] [Monoid H]
  (J : AutomorphyFactor G X H) (q : G →* Q)

/-- The factor is constant on the fibres of a group homomorphism exactly when it is
trivial on the kernel. No action of the target group is needed for this test. -/
theorem factorsThrough_iff :
    Function.FactorsThrough J q ↔ ∀ g ∈ q.ker, ∀ x, J g x = 1 := by
  constructor
  · intro h g hg x
    rw [h ((MonoidHom.mem_ker.mp hg).trans (_root_.map_one q).symm), J.map_one]
  · intro h a b hab
    have hk : a * b⁻¹ ∈ q.ker := by simp [MonoidHom.mem_ker, hab]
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
theorem comap_descend : (J.descend q hq hact hker).comap q hact = J :=
  ext fun g _ ↦ by rw [comap_apply, descend_apply]

@[simp]
theorem descend_comap (K : AutomorphyFactor Q X H)
    (h : ∀ g ∈ q.ker, ∀ x, K.comap q hact g x = 1) :
    (K.comap q hact).descend q hq hact h = K :=
  comap_injective q hact hq (comap_descend _ _ _ _ _)

include hq in
/-- **Descent criterion.** A unique factor on the quotient induces the given factor
if and only if the kernel acts trivially on every fibre. -/
theorem existsUnique_comap_eq_iff :
    (∃! K : AutomorphyFactor Q X H, K.comap q hact = J) ↔
      ∀ g ∈ q.ker, ∀ x, J g x = 1 := by
  refine ⟨fun ⟨K, hK, _⟩ g hg x ↦ ?_, fun h ↦
    ⟨J.descend q hq hact h, J.comap_descend q hq hact h,
      fun _ he ↦ comap_injective q hact hq (he.trans (J.comap_descend q hq hact h).symm)⟩⟩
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
theorem map_descend {H' : Type*} [Monoid H'] (φ : H →* H') :
    (J.descend q hq hact hker).map φ =
      (J.map φ).descend q hq hact (fun g hg x ↦ by simp [hker g hg]) := by
  apply ext
  rw [hq.forall]
  simp

end Descent

section Frame

/-- A frame change conjugates the action of each point stabilizer, so it cannot remove
a nontrivial stabilizer action on the fibre. -/
theorem changeFrame_eq_one_iff_of_smul_eq {G X H : Type*} [Monoid G] [MulAction G X] [Group H]
    (J : AutomorphyFactor G X H) (u : X → H) {g : G} {x : X} (hg : g • x = x) :
    J.changeFrame u g x = 1 ↔ J g x = 1 := by
  rw [changeFrame_apply, hg]
  simp [mul_inv_eq_one]

variable {G Q X H : Type*} [Group G] [Group Q] [MulAction G X] [MulAction Q X] [Group H]
  (J : AutomorphyFactor G X H) (q : G →* Q) (hact : ∀ g (x : X), q g • x = g • x)

/-- The same frame change works on the descended coefficient. -/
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
      K.comap (QuotientGroup.mk' _) (quotientKerToPermHom_mk_smul G X) = J) ↔
        ∀ g : G, (∀ x : X, g • x = x) → ∀ x, J g x = 1 := by
  rw [J.existsUnique_comap_eq_iff (QuotientGroup.mk' (toPermHom G X).ker)
    QuotientGroup.mk_surjective (quotientKerToPermHom_mk_smul G X), QuotientGroup.ker_mk']
  simp only [mem_ker_toPermHom_iff]

end TauCeti.AutomorphicBundles.AutomorphyFactor
