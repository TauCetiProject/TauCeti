/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.SimpleWeyl
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# The torus of Steinberg's presented group

For a valid Dynkin type `t` and a commutative ring `A`, let `St` be the group presented by
Steinberg's relations, `TauCeti.DynkinType.steinbergRelators`. Its **coroot words**
`H_γ(s) = W_γ(s) W_γ(1)⁻¹` form a homomorphism `Aˣ →* St` for every root `γ`, by the
multiplicativity relators. This file shows that the coroot words at the simple roots behave in
`St` exactly as the simple coroots of the simply connected Chevalley group `G_sc(t)`:

* `H_{αᵢ}(s)` acts on every root generator through the Cartan integer,
  `H_{αᵢ}(s) X_γ(u) H_{αᵢ}(s)⁻¹ = X_γ(s ^ ⟨γ, αᵢ^∨⟩ u)`;
* consequently `H_{αᵢ}(s)` commutes with every coroot word `H_γ(s')`;
* so the coroot words at the simple roots assemble into a homomorphism
  `T : (Fin t.rank → Aˣ) →* St`, `s ↦ ∏ᵢ H_{αᵢ}(sᵢ)`, the torus of `St`, which acts on each root
  generator through its root, `T(s) X_γ(u) T(s)⁻¹ = X_γ(γ(s) u)`;
* Steinberg's homomorphism `X_γ(u) ↦ x_γ(u)` carries `T` to the torus of `G_sc(t)` in
  fundamental-weight coordinates, so `T` is injective and Steinberg's homomorphism is injective on
  its range.

The conjugation formula at a root `γ ≠ ±αᵢ` is transported from `G_sc(t)` through the
injectivity of Steinberg's homomorphism on the positive and negative subgroups, using that
`W_{αᵢ}(s)` normalizes the punctured positive and negative subgroups; at `γ = ±αᵢ` it follows from
the rank-one relations alone. Everything holds over every commutative ring.

In Steinberg's proof that his relations present `G_sc(t)` over a field, the isomorphism of the
torus of `St` with that of `G_sc(t)`, together with the isomorphisms `Û ≅ U` and `Û⁻ ≅ U⁻` of the
positive and negative subgroups, makes his homomorphism injective on the Borel subgroup of `St`.

## Main definitions

All declarations are in the namespace `TauCeti.DynkinType`.

* `steinbergCoroot`: the coroot words `H_γ : Aˣ →* St`.
* `steinbergTorus`: the torus `T : (Fin t.rank → Aˣ) →* St`, `s ↦ ∏ᵢ H_{αᵢ}(sᵢ)`.

## Main results

* `ChevalleyDatum.steinbergLift_steinbergCoroot`: Steinberg's homomorphism carries `H_γ(s)` to the
  coroot value `h_γ(s)` of every Chevalley datum.
* `steinbergCoroot_conj_steinbergRootSubgroup_self`: the rank-one relation
  `H_γ(s) X_γ(u) H_γ(s)⁻¹ = X_γ(s² u)`, and its companion at `-γ`.
* `steinbergCoroot_simpleIndex_conj_steinbergRootSubgroup`: the action of `H_{αᵢ}(s)` on the root
  generators at every root.
* `commute_steinbergCoroot_simpleIndex`: `H_{αᵢ}(s)` commutes with every coroot word.
* `steinbergTorus_conj_steinbergRootSubgroup`: the action of the torus on the root generators.
* `steinbergLift_steinbergTorus`: Steinberg's homomorphism carries `T` to the torus of `G_sc(t)`.
* `steinbergTorus_injective` and `injOn_steinbergLift_range_steinbergTorus`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemmas 19 and 20, and Chapter 6, proof
  of Theorem 8.
* R. W. Carter, *Simple Groups of Lie Type*, Chapter 12.
-/

public section

open Multiplicative

namespace TauCeti.DynkinType

universe u

/-! ## Coroot words -/

section Coroot

variable (t : DynkinType) (ht : t.Valid) (A : Type u) [CommRing A]

/-- **The coroot words of Steinberg's presented group**: `H_γ(s) = W_γ(s) W_γ(1)⁻¹`, a
homomorphism `Aˣ →* St` by the multiplicativity relators. -/
noncomputable def steinbergCoroot (γ : Fin t.numRoots) :
    Aˣ →* PresentedGroup (t.steinbergRelators ht A) where
  toFun s := t.steinbergWeylElement ht A γ s * (t.steinbergWeylElement ht A γ 1)⁻¹
  map_one' := mul_inv_cancel _
  map_mul' s s' := by
    have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem
      ((t.mem_steinbergRelators ht A).mpr (IsSteinbergRelator.coroot_mul γ s s'))
    simp only [steinbergWeylWord_def, map_mul, map_inv, ← steinbergRootSubgroup_ofAdd] at h
    simp only [steinbergWeylElement_eq]
    exact h.symm

/-- The coroot word is `H_γ(s) = W_γ(s) W_γ(1)⁻¹`. -/
theorem steinbergCoroot_apply (γ : Fin t.numRoots) (s : Aˣ) :
    t.steinbergCoroot ht A γ s =
      t.steinbergWeylElement ht A γ s * (t.steinbergWeylElement ht A γ 1)⁻¹ :=
  (rfl)

end Coroot

variable {t : DynkinType} {ht : t.Valid} {A : Type u} [CommRing A]

/-- Steinberg's homomorphism carries the coroot word `H_γ(s)` to the coroot value `h_γ(s)` of every
Chevalley datum. -/
@[simp]
theorem ChevalleyDatum.steinbergLift_steinbergCoroot (D : ChevalleyDatum t ht) (A : Type u)
    [CommRing A] (γ : Fin t.numRoots) (s : Aˣ) :
    D.steinbergLift A (t.steinbergCoroot ht A γ s) = D.corootPoints γ A s := by
  rw [steinbergCoroot_apply, map_mul, map_inv, steinbergLift_steinbergWeylElement,
    steinbergLift_steinbergWeylElement, weylElement_mul_inv_weylElement, inv_one, mul_one]

/-- The coroot word is `H_γ(s) = W_γ(s) W_γ(-1)`. -/
theorem steinbergCoroot_eq_mul_steinbergWeylElement_neg_one (γ : Fin t.numRoots) (s : Aˣ) :
    t.steinbergCoroot ht A γ s =
      t.steinbergWeylElement ht A γ s * t.steinbergWeylElement ht A γ (-1) := by
  rw [steinbergCoroot_apply, steinbergWeylElement_inv]

/-- **The rank-one action of a coroot word on its own root**:
`H_γ(s) X_γ(u) H_γ(s)⁻¹ = X_γ(s² u)`, from the rank-one relations alone. -/
theorem steinbergCoroot_conj_steinbergRootSubgroup_self (γ : Fin t.numRoots) (s : Aˣ) (u : A) :
    t.steinbergCoroot ht A γ s * t.steinbergRootSubgroup ht A γ (ofAdd u) *
        (t.steinbergCoroot ht A γ s)⁻¹ =
      t.steinbergRootSubgroup ht A γ (ofAdd ((s : A) ^ 2 * u)) := by
  have h := steinbergWeylElement_conj_steinbergRootSubgroup_self t ht A γ (-1) u
  calc _ = t.steinbergWeylElement ht A γ s *
          (t.steinbergWeylElement ht A γ (-1) * t.steinbergRootSubgroup ht A γ (ofAdd u) *
            (t.steinbergWeylElement ht A γ (-1))⁻¹) * (t.steinbergWeylElement ht A γ s)⁻¹ := by
        rw [steinbergCoroot_eq_mul_steinbergWeylElement_neg_one]
        group
    _ = _ := by
        rw [h, steinbergWeylElement_conj_steinbergRootSubgroup_reflectionPerm_self]
        simp

/-- **The rank-one action of a coroot word on the opposite root**:
`H_γ(s) X_{-γ}(u) H_γ(s)⁻¹ = X_{-γ}(s⁻² u)`, from the rank-one relations alone. -/
theorem steinbergCoroot_conj_steinbergRootSubgroup_reflectionPerm_self (γ : Fin t.numRoots)
    (s : Aˣ) (u : A) :
    t.steinbergCoroot ht A γ s *
        t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
          (ofAdd u) * (t.steinbergCoroot ht A γ s)⁻¹ =
      t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
        (ofAdd (((s⁻¹ : Aˣ) : A) ^ 2 * u)) := by
  have h := steinbergWeylElement_conj_steinbergRootSubgroup_reflectionPerm_self t ht A γ (-1) u
  calc _ = t.steinbergWeylElement ht A γ s *
          (t.steinbergWeylElement ht A γ (-1) *
            t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
              (ofAdd u) * (t.steinbergWeylElement ht A γ (-1))⁻¹) *
          (t.steinbergWeylElement ht A γ s)⁻¹ := by
        rw [steinbergCoroot_eq_mul_steinbergWeylElement_neg_one]
        group
    _ = _ := by
        rw [h, steinbergWeylElement_conj_steinbergRootSubgroup_self]
        simp

/-! ## The action of the simple coroot words on the root generators -/

/-- Conjugation by an element `g` normalizing a subgroup `K` on which Steinberg's homomorphism to
`G_sc(t)` is injective is read off in `G_sc(t)`, for generators lying in `K`. -/
private theorem conj_steinbergRootSubgroup_of_mem_normalizer
    {K H : Subgroup (PresentedGroup (t.steinbergRelators ht A))} (hKH : K ≤ H)
    (hinj : Set.InjOn ((t.scChevalleyDatum ht).steinbergLift A) H)
    {g : PresentedGroup (t.steinbergRelators ht A)} (hg : g ∈ Subgroup.normalizer (K : Set _))
    {γ : Fin t.numRoots} (hγ : ∀ a, t.steinbergRootSubgroup ht A γ a ∈ K) (u v : A)
    (h : (t.scChevalleyDatum ht).steinbergLift A g *
        (t.scChevalleyDatum ht).rootSubgroupPoints γ A (ofAdd u) *
        ((t.scChevalleyDatum ht).steinbergLift A g)⁻¹ =
      (t.scChevalleyDatum ht).rootSubgroupPoints γ A (ofAdd v)) :
    g * t.steinbergRootSubgroup ht A γ (ofAdd u) * g⁻¹ =
      t.steinbergRootSubgroup ht A γ (ofAdd v) :=
  hinj (hKH ((Subgroup.mem_normalizer_iff.mp hg _).mp (hγ _))) (hKH (hγ _)) (by
    simpa only [map_mul, map_inv, steinbergRootSubgroup_apply, ChevalleyDatum.steinbergLift_of,
      toAdd_ofAdd] using h)

/-- **The action of a simple coroot word on the root generators.** For a simple root `αᵢ`, a unit
`s`, every root `γ` and every `u`, `H_{αᵢ}(s) X_γ(u) H_{αᵢ}(s)⁻¹ = X_γ(s ^ ⟨γ, αᵢ^∨⟩ u)`, over
every commutative ring. -/
theorem steinbergCoroot_simpleIndex_conj_steinbergRootSubgroup (i : Fin t.rank)
    (γ : Fin t.numRoots) (s : Aˣ) (u : A) :
    t.steinbergCoroot ht A (t.simpleIndex ht i) s * t.steinbergRootSubgroup ht A γ (ofAdd u) *
        (t.steinbergCoroot ht A (t.simpleIndex ht i) s)⁻¹ =
      t.steinbergRootSubgroup ht A γ
        (ofAdd (((s ^ (t.simplyConnectedRootDatum ht).pairing γ (t.simpleIndex ht i) : Aˣ) : A) *
          u)) := by
  by_cases h₁ : γ = t.simpleIndex ht i
  · subst h₁
    rw [steinbergCoroot_conj_steinbergRootSubgroup_self, RootPairing.pairing_same]
    simp
  by_cases h₂ : γ = (t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
    (t.simpleIndex ht i)
  · subst h₂
    rw [steinbergCoroot_conj_steinbergRootSubgroup_reflectionPerm_self,
      RootPairing.pairing_reflectionPerm_self_left, RootPairing.pairing_same]
    simp
  -- At the other roots, transport the formula from `G_sc(t)`.
  have hG := (t.scChevalleyDatum ht).corootPoints_conj_rootSubgroupPoints (t.simpleIndex ht i) A
    γ s u
  rw [← ChevalleyDatum.steinbergLift_steinbergCoroot] at hG
  have hW (K : Subgroup (PresentedGroup (t.steinbergRelators ht A)))
      (hK : ∀ s', t.steinbergWeylElement ht A (t.simpleIndex ht i) s' ∈
        Subgroup.normalizer (K : Set _)) :
      t.steinbergCoroot ht A (t.simpleIndex ht i) s ∈ Subgroup.normalizer (K : Set _) := by
    rw [steinbergCoroot_apply]
    exact mul_mem (hK s) (inv_mem (hK 1))
  rcases mem_posRoots_or_mem_negRoots (t.rationalRootSystem ht) (t.rationalBase ht) γ with hγ | hγ
  · exact conj_steinbergRootSubgroup_of_mem_normalizer
      (steinbergPuncturedPositiveSubgroup_le_steinbergPositiveSubgroup t ht A i)
      (injOn_steinbergLift_steinbergPositiveSubgroup A)
      (hW _ (steinbergWeylElement_simpleIndex_mem_normalizer_steinbergPuncturedPositiveSubgroup i))
      (steinbergRootSubgroup_mem_steinbergPuncturedPositiveSubgroup ⟨hγ, h₁⟩) u _ hG
  · exact conj_steinbergRootSubgroup_of_mem_normalizer
      (steinbergPuncturedNegativeSubgroup_le_steinbergNegativeSubgroup t ht A i)
      (injOn_steinbergLift_steinbergNegativeSubgroup A)
      (hW _ (steinbergWeylElement_simpleIndex_mem_normalizer_steinbergPuncturedNegativeSubgroup i))
      (steinbergRootSubgroup_mem_steinbergPuncturedNegativeSubgroup ⟨hγ, h₂⟩) u _ hG

/-! ## Commutation of coroot words -/

/-- An element `g` rescaling the generators at `γ` by a unit `c` and those at `-γ` by `c⁻¹`
conjugates Steinberg's Weyl element `W_γ(s)` to `W_γ(c s)`. -/
theorem mul_steinbergWeylElement_mul_inv_of_forall_conj
    {g : PresentedGroup (t.steinbergRelators ht A)} {γ : Fin t.numRoots} {c : Aˣ}
    (hpos : ∀ u : A, g * t.steinbergRootSubgroup ht A γ (ofAdd u) * g⁻¹ =
      t.steinbergRootSubgroup ht A γ (ofAdd ((c : A) * u)))
    (hneg : ∀ u : A,
      g * t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
          (ofAdd u) * g⁻¹ =
        t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
          (ofAdd (((c⁻¹ : Aˣ) : A) * u)))
    (s : Aˣ) :
    g * t.steinbergWeylElement ht A γ s * g⁻¹ = t.steinbergWeylElement ht A γ (c * s) := by
  rw [steinbergWeylElement_eq, steinbergWeylElement_eq]
  calc _ = g * t.steinbergRootSubgroup ht A γ (ofAdd (s : A)) * g⁻¹ *
        (g * t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
          (ofAdd (-((s⁻¹ : Aˣ) : A))) * g⁻¹) *
        (g * t.steinbergRootSubgroup ht A γ (ofAdd (s : A)) * g⁻¹) := by group
    _ = _ := by
      rw [hpos, hneg, mul_inv, Units.val_mul, Units.val_mul, mul_neg]

/-- An element `g` rescaling the generators at `γ` by a unit `c` and those at `-γ` by `c⁻¹`
commutes with every coroot word `H_γ(s)`. -/
theorem commute_steinbergCoroot_of_forall_conj
    {g : PresentedGroup (t.steinbergRelators ht A)} {γ : Fin t.numRoots} {c : Aˣ}
    (hpos : ∀ u : A, g * t.steinbergRootSubgroup ht A γ (ofAdd u) * g⁻¹ =
      t.steinbergRootSubgroup ht A γ (ofAdd ((c : A) * u)))
    (hneg : ∀ u : A,
      g * t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
          (ofAdd u) * g⁻¹ =
        t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
          (ofAdd (((c⁻¹ : Aˣ) : A) * u)))
    (s : Aˣ) :
    Commute g (t.steinbergCoroot ht A γ s) := by
  rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul]
  calc
    _ = g * t.steinbergWeylElement ht A γ s * g⁻¹ *
        (g * t.steinbergWeylElement ht A γ 1 * g⁻¹)⁻¹ := by
      rw [steinbergCoroot_apply]
      group
    _ = t.steinbergCoroot ht A γ (c * s) * (t.steinbergCoroot ht A γ c)⁻¹ := by
      rw [mul_steinbergWeylElement_mul_inv_of_forall_conj hpos hneg,
        mul_steinbergWeylElement_mul_inv_of_forall_conj hpos hneg, steinbergCoroot_apply,
        steinbergCoroot_apply, mul_one]
      group
    _ = _ := by
      rw [← map_inv, ← map_mul, mul_comm c s, mul_inv_cancel_right]

/-- **The simple coroot words commute with every coroot word**: `H_{αᵢ}(s)` and `H_γ(s')` commute
for every simple root `αᵢ`, root `γ` and units `s`, `s'`. -/
theorem commute_steinbergCoroot_simpleIndex (i : Fin t.rank) (γ : Fin t.numRoots) (s s' : Aˣ) :
    Commute (t.steinbergCoroot ht A (t.simpleIndex ht i) s) (t.steinbergCoroot ht A γ s') :=
  commute_steinbergCoroot_of_forall_conj
    (c := s ^ (t.simplyConnectedRootDatum ht).pairing γ (t.simpleIndex ht i))
    (steinbergCoroot_simpleIndex_conj_steinbergRootSubgroup i γ s) (fun u => by
      rw [steinbergCoroot_simpleIndex_conj_steinbergRootSubgroup,
        RootPairing.pairing_reflectionPerm_self_left, zpow_neg]) s'

/-! ## The torus -/

variable (t ht A) in
/-- **The torus of Steinberg's presented group**: `T(s) = ∏ᵢ H_{αᵢ}(sᵢ)`, a homomorphism
`(Fin t.rank → Aˣ) →* St` because the simple coroot words commute. Its parameter is read in
fundamental-weight coordinates, like that of the torus of `G_sc(t)`. -/
noncomputable def steinbergTorus :
    (Fin t.rank → Aˣ) →* PresentedGroup (t.steinbergRelators ht A) :=
  MonoidHom.noncommPiCoprod (fun i => t.steinbergCoroot ht A (t.simpleIndex ht i))
    fun _ j _ s s' => commute_steinbergCoroot_simpleIndex _ (t.simpleIndex ht j) s s'

/-- The torus at the `i`-th coordinate is the simple coroot word: `T(Pi.mulSingle i s) =
H_{αᵢ}(s)`. -/
@[simp]
theorem steinbergTorus_mulSingle (i : Fin t.rank) (s : Aˣ) :
    t.steinbergTorus ht A (Pi.mulSingle i s) = t.steinbergCoroot ht A (t.simpleIndex ht i) s :=
  MonoidHom.noncommPiCoprod_mulSingle (fun i => t.steinbergCoroot ht A (t.simpleIndex ht i)) i s

/-- The range of the torus is generated by the simple coroot words. -/
theorem range_steinbergTorus :
    (t.steinbergTorus ht A).range =
      ⨆ i, (t.steinbergCoroot ht A (t.simpleIndex ht i)).range :=
  MonoidHom.noncommPiCoprod_range _

/-- **The action of the torus on the root generators**: `T(s) X_γ(u) T(s)⁻¹ = X_γ(γ(s) u)`, where
`γ(s) = ∏ᵢ sᵢ ^ γᵢ` is the root `γ` in fundamental-weight coordinates, evaluated at `s`. -/
theorem steinbergTorus_conj_steinbergRootSubgroup (γ : Fin t.numRoots) (s : Fin t.rank → Aˣ)
    (u : A) :
    t.steinbergTorus ht A s * t.steinbergRootSubgroup ht A γ (ofAdd u) *
        (t.steinbergTorus ht A s)⁻¹ =
      t.steinbergRootSubgroup ht A γ
        (ofAdd ((torusCharacter s ((t.simplyConnectedRootDatum ht).root γ) : A) * u)) := by
  induction s using Pi.mulSingle_induction generalizing u with
  | one => simp
  | mul s s' hs hs' =>
    rw [map_mul, mul_inv_rev, torusCharacter_mul, Units.val_mul,
      mul_assoc ((torusCharacter s ((t.simplyConnectedRootDatum ht).root γ) : Aˣ) : A), ← hs,
      ← hs']
    group
  | mulSingle i x =>
    rw [steinbergTorus_mulSingle, steinbergCoroot_simpleIndex_conj_steinbergRootSubgroup,
      torusCharacter_mulSingle, ← RootPairing.root_coroot'_eq_pairing, coroot'_simpleIndex_apply]

/-- **Steinberg's homomorphism carries the torus of `St` to the torus of `G_sc(t)`**: the point
with parameter `s` goes to the point with the same parameter, both tori being parametrized in
fundamental-weight coordinates. -/
@[simp]
theorem steinbergLift_steinbergTorus (s : Fin t.rank → Aˣ) :
    (t.scChevalleyDatum ht).steinbergLift A (t.steinbergTorus ht A s) =
      (t.scChevalleyDatum ht).torusPoints A s := by
  induction s using Pi.mulSingle_induction with
  | one => simp
  | mul s s' hs hs' => rw [map_mul, map_mul, hs, hs', map_mul]
  | mulSingle i x =>
    rw [steinbergTorus_mulSingle, ChevalleyDatum.steinbergLift_steinbergCoroot,
      ← ChevalleyDatum.simpleCorootPoints_eq_corootPoints,
      ChevalleyDatum.simpleCorootPoints_eq_torusPoints,
      ChevalleyDatum.simpleCorootParameter_eq_fullWeightTorusRestriction,
      scChevalleyDatum_fullWeightTorusRestriction]

/-- **The torus of Steinberg's presented group is faithful**, over every commutative ring. -/
theorem steinbergTorus_injective : Function.Injective (t.steinbergTorus ht A) := fun s s' h =>
  (t.scChevalleyDatum ht).torusPoints_injective A (by
    rw [← steinbergLift_steinbergTorus, ← steinbergLift_steinbergTorus, h])

/-- **Steinberg's homomorphism is injective on the torus** of the presented group, over every
commutative ring. -/
theorem injOn_steinbergLift_range_steinbergTorus :
    Set.InjOn ((t.scChevalleyDatum ht).steinbergLift A) (t.steinbergTorus ht A).range := by
  rintro _ ⟨s, rfl⟩ _ ⟨s', rfl⟩ h
  rw [steinbergLift_steinbergTorus, steinbergLift_steinbergTorus] at h
  rw [(t.scChevalleyDatum ht).torusPoints_injective A h]

end TauCeti.DynkinType
