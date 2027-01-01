/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Datum
public import TauCeti.RepresentationTheory.BaseChange.Quotient
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# Periodic systems of modules indexed by the lattices of an EL datum

Let `(B, V, O_B, 𝓛)` be an EL datum over `O` and let `R` be an `O`-algebra. This file defines the
functors `Λ ↦ M_Λ` from `𝓛` to `O_B ⊗ R`-modules with periodicity isomorphisms
`θ_b : M_Λ^b ≃ M_{bΛ}`, for the units `b` of `B` normalizing `O_B`. Here `M_Λ^b` is `M_Λ` with the
action of `O_B` conjugated by `b`, so that `θ_b (a m) = (b a b⁻¹) θ_b m` on `M_Λ` itself. The
isomorphisms `θ_b` commute with the transition maps, satisfy `θ_{cb} = θ_c θ_b`, and for `b ∈ O_B`
the composite of `θ_b` with the transition map `M_{bΛ} → M_Λ` is multiplication by `b`.

The transition maps and the periodicity isomorphisms are packaged as one family of maps
`map b : M_Λ → M_{Λ'}`, defined whenever `b Λ ⊆ Λ'`: this is `θ_b` followed by the transition map of
`b Λ ⊆ Λ'`. The conditions above then become `map c ∘ map b = map (c b)` and `map b = b` on `M_Λ`
for `b ∈ O_B`, and no lattices have to be identified along the equality `(c b) Λ = c (b Λ)`. The two
descriptions are equivalent: `transition` and `periodicity` recover the original maps, and
`ofTransition` constructs a system from them.

## Main definitions

* `TauCeti.ELDatum.PeriodicSystem D R`: periodic systems of modules over `R`.
* `TauCeti.ELDatum.PeriodicSystem.transition`, `.periodicity`: the transition maps and `θ_b`.
* `TauCeti.ELDatum.PeriodicSystem.ofTransition`: a system from its transition maps and the `θ_b`.
* `TauCeti.ELDatum.PeriodicSystem.quotient`: the cokernel of a transition map, as a representation
  of `O_B`.
* `TauCeti.ELDatum.PeriodicSystem.Iso`: isomorphisms of periodic systems. The automorphisms of a
  system form a group.
* `TauCeti.ELDatum.PeriodicSystem.baseChange`: extension of scalars, with
  `TauCeti.ELDatum.PeriodicSystem.baseChangeSelfIso` for the identity of `R` and
  `TauCeti.ELDatum.PeriodicSystem.baseChangeTowerIso` for a tower `R → S → T`.
* `TauCeti.ELDatum.PeriodicSystem.toBaseChange P S Λ`: the map `M_Λ → S ⊗ M_Λ`, `m ↦ 1 ⊗ m`.

## Main results

* `TauCeti.ELDatum.PeriodicSystem.transition_bijective_of_isUnit`: over a discrete valuation ring
  `O`, the transition maps are bijective if an element of the maximal ideal is invertible in `R`.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Definition 3.6.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Definition 21.6.1.
-/

public section

open TensorProduct

universe u v w w' w'' w'''

namespace TauCeti.ELDatum

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V]

/-- A *periodic system of modules* over an `O`-algebra `R`, for an EL datum `(B, V, O_B, 𝓛)`: a
family of `R`-modules `M_Λ`, `Λ ∈ 𝓛`, with an `O`-algebra action of `O_B` by `R`-linear maps, and
for each `b` normalizing `O_B` and all `Λ`, `Λ'` with `b Λ ⊆ Λ'` a map `M_Λ → M_{Λ'}`. This map is
semilinear for conjugation by `b`, the maps compose as the elements `b` multiply, and for `b ∈ O_B`
with `b Λ ⊆ Λ` the map `M_Λ → M_Λ` is the action of `b`.

For `b = 1` these are the transition maps of the system, and for `Λ' = b Λ` its periodicity
isomorphisms. -/
structure PeriodicSystem (D : ELDatum O K B V) (R : Type u) [CommRing R] [Algebra O R] where
  /-- The module `M_Λ` attached to a lattice. -/
  obj : D.Lattice → Type w
  [addCommGroup : ∀ Λ, AddCommGroup (obj Λ)]
  [module : ∀ Λ, Module R (obj Λ)]
  /-- The action of the order `O_B` on `M_Λ`. -/
  action : ∀ Λ, D.order →+* Module.End R (obj Λ)
  /-- The two actions of `O` on `M_Λ`, through `O_B` and through `R`, agree. -/
  action_algebraMap : ∀ Λ (c : O) (m : obj Λ),
    action Λ (algebraMap O D.order c) m = algebraMap O R c • m
  /-- The map `M_Λ → M_{Λ'}` lying over multiplication by `b`, when `b Λ ⊆ Λ'`. -/
  map : ∀ (b : D.normalizer) {Λ Λ' : D.Lattice}, b • Λ ≤ Λ' → obj Λ →ₗ[R] obj Λ'
  /-- The map lying over `b` is semilinear for conjugation by `b`. -/
  map_action : ∀ (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ') (a : D.order) (m : obj Λ),
    map b h (action Λ a m) = action Λ' (D.order.conjAut b a) (map b h m)
  /-- The composite of the maps lying over `b` and `c` lies over `c b`. The inclusion `h''` follows
  from the other two, and is an argument so that the equation can be used with any proof of it. -/
  map_map : ∀ (b c : D.normalizer) {Λ Λ' Λ'' : D.Lattice} (h : b • Λ ≤ Λ') (h' : c • Λ' ≤ Λ'')
    (h'' : (c * b) • Λ ≤ Λ'') (m : obj Λ), map c h' (map b h m) = map (c * b) h'' m
  /-- For `b ∈ O_B` the map `M_Λ → M_Λ` lying over `b` is multiplication by `b`. -/
  map_eq_action : ∀ (b : D.normalizer) (a : D.order), ((b : Bˣ) : B) = a → ∀ {Λ : D.Lattice}
    (h : b • Λ ≤ Λ) (m : obj Λ), map b h m = action Λ a m

namespace PeriodicSystem

attribute [instance] addCommGroup module

attribute [simp] action_algebraMap map_action

variable {D : ELDatum O K B V} {R : Type u} [CommRing R] [Algebra O R]

section Transition

variable (P : D.PeriodicSystem R)

/-- The `R`-linear representation of the multiplicative monoid of `O_B` on the module `M_Λ`. -/
@[expose] def rep (Λ : D.Lattice) : Representation R D.order (P.obj Λ) :=
  (P.action Λ).toMonoidHom

@[simp]
theorem rep_apply (Λ : D.Lattice) (a : D.order) : P.rep Λ a = P.action Λ a :=
  rfl

/-- The map lying over `1` from a module of the system to itself is the identity. -/
@[simp]
theorem map_one {Λ : D.Lattice} (h : (1 : D.normalizer) • Λ ≤ Λ) (m : P.obj Λ) :
    P.map 1 h m = m := by
  rw [P.map_eq_action 1 1 (by simp) h, _root_.map_one, one_apply_eq_self]

/-- The transition map `M_Λ → M_{Λ'}` of a periodic system for `Λ ⊆ Λ'`. It is linear over
`O_B`. -/
def transition {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') : (P.rep Λ).IntertwiningMap (P.rep Λ') where
  toLinearMap := P.map 1 ((one_smul D.normalizer Λ).trans_le h)
  isIntertwining' a := LinearMap.ext fun m ↦ by simp [P.map_action]

/-- The transition maps are the maps lying over `1`. -/
theorem transition_apply {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (m : P.obj Λ) :
    P.transition h m = P.map 1 ((one_smul D.normalizer Λ).trans_le h) m :=
  (rfl)

/-- The transition maps are linear over `O_B`. -/
@[simp]
theorem transition_action {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (a : D.order) (m : P.obj Λ) :
    P.transition h (P.action Λ a m) = P.action Λ' a (P.transition h m) := by
  simpa only [rep_apply] using (P.transition h).isIntertwining _ _ a m

@[simp]
theorem transition_refl {Λ : D.Lattice} (h : Λ ≤ Λ) (m : P.obj Λ) : P.transition h m = m := by
  rw [transition_apply, map_one]

/-- The transition maps are functorial. -/
@[simp]
theorem transition_transition {Λ Λ' Λ'' : D.Lattice} (h : Λ ≤ Λ') (h' : Λ' ≤ Λ'') (m : P.obj Λ) :
    P.transition h' (P.transition h m) = P.transition (h.trans h') m := by
  simp only [transition_apply]
  rw [P.map_map 1 1 _ _ (by simpa using h.trans h')]
  simp only [mul_one]

/-- The transition map between the modules of two lattices which contain each other, and so are
equal, is bijective. -/
theorem bijective_transition {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (h' : Λ' ≤ Λ) :
    Function.Bijective (P.transition h) :=
  Function.bijective_iff_has_inverse.2
    ⟨P.transition h', fun m ↦ by simp, fun m ↦ by simp⟩

/-- The periodicity isomorphism `θ_b : M_Λ ≃ M_{bΛ}` of a periodic system. It is `R`-linear, and
semilinear over `O_B` for conjugation by `b` (`periodicity_action`). -/
def periodicity (b : D.normalizer) (Λ : D.Lattice) : P.obj Λ ≃ₗ[R] P.obj (b • Λ) :=
  .ofLinearMap (P.map b le_rfl) (P.map b⁻¹ (inv_smul_smul b Λ).le)
    (LinearMap.ext fun m ↦ by
      rw [LinearMap.comp_apply, P.map_map _ _ _ _ (by simp)]
      simp only [mul_inv_cancel, map_one, LinearMap.id_apply])
    (LinearMap.ext fun m ↦ by
      rw [LinearMap.comp_apply, P.map_map _ _ _ _ (by simp)]
      simp only [inv_mul_cancel, map_one, LinearMap.id_apply])

/-- The periodicity isomorphisms are the maps lying over `b` with target `M_{bΛ}`. -/
theorem periodicity_apply (b : D.normalizer) (Λ : D.Lattice) (m : P.obj Λ) :
    P.periodicity b Λ m = P.map b le_rfl m :=
  (rfl)

/-- The inverses of the periodicity isomorphisms are the maps lying over `b⁻¹` with source
`M_{bΛ}`. -/
theorem periodicity_symm_apply (b : D.normalizer) (Λ : D.Lattice) (m : P.obj (b • Λ)) :
    (P.periodicity b Λ).symm m = P.map b⁻¹ (inv_smul_smul b Λ).le m :=
  (rfl)

/-- The periodicity isomorphism `θ_b` is linear over `O_B` from the conjugate `M_Λ^b` to `M_{bΛ}`:
it satisfies `θ_b (a m) = (b a b⁻¹) θ_b m`. -/
@[simp]
theorem periodicity_action (b : D.normalizer) (Λ : D.Lattice) (a : D.order) (m : P.obj Λ) :
    P.periodicity b Λ (P.action Λ a m) =
      P.action (b • Λ) (D.order.conjAut b a) (P.periodicity b Λ m) := by
  simp only [periodicity_apply, P.map_action]

/-- The map lying over `b` is `θ_b` followed by a transition map. -/
theorem map_eq_transition_periodicity (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ')
    (m : P.obj Λ) : P.map b h m = P.transition h (P.periodicity b Λ m) := by
  rw [transition_apply, periodicity_apply, P.map_map _ _ _ _ (by simpa using h)]
  simp only [one_mul]

/-- The periodicity isomorphisms commute with the transition maps. -/
@[simp]
theorem periodicity_transition (b : D.normalizer) {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (m : P.obj Λ) :
    P.periodicity b Λ' (P.transition h m) =
      P.transition ((Lattice.smul_le_smul_iff b).2 h) (P.periodicity b Λ m) := by
  rw [← map_eq_transition_periodicity, transition_apply, periodicity_apply,
    P.map_map _ _ _ _ (by simpa using h)]
  simp only [mul_one]

/-- The cocycle condition `θ_c θ_b = θ_{cb}` for the periodicity isomorphisms. The two sides lie in
the modules of the equal lattices `c (b Λ)` and `(c b) Λ`, which a transition map identifies. -/
theorem periodicity_periodicity (b c : D.normalizer) (Λ : D.Lattice) (m : P.obj Λ) :
    P.periodicity c (b • Λ) (P.periodicity b Λ m) =
      P.transition (mul_smul c b Λ).le (P.periodicity (c * b) Λ m) := by
  rw [← map_eq_transition_periodicity, periodicity_apply, periodicity_apply, P.map_map]

/-- For `b ∈ O_B`, the composite `M_Λ → M_{bΛ} → M_Λ` of the periodicity isomorphism and the
transition map is multiplication by `b`. -/
theorem transition_periodicity (b : D.normalizer) (a : D.order) (hab : ((b : Bˣ) : B) = a)
    {Λ : D.Lattice} (h : b • Λ ≤ Λ) (m : P.obj Λ) :
    P.transition h (P.periodicity b Λ m) = P.action Λ a m := by
  rw [← map_eq_transition_periodicity, P.map_eq_action b a hab]

/-- For `b` the image of `c ∈ O`, the composite `M_Λ → M_{bΛ} → M_Λ` of the periodicity isomorphism
and the transition map is multiplication by `c`. In particular it vanishes if `c = 0` in `R`. -/
theorem transition_periodicity_algebraMap (b : D.normalizer) (c : O)
    (hbc : ((b : Bˣ) : B) = algebraMap O B c) {Λ : D.Lattice} (h : b • Λ ≤ Λ) (m : P.obj Λ) :
    P.transition h (P.periodicity b Λ m) = algebraMap O R c • m := by
  rw [P.transition_periodicity b (algebraMap O D.order c) hbc, P.action_algebraMap]

/-- If an element of the maximal ideal of `O` is invertible in `R`, the transition maps of every
periodic system over `R` are bijective. -/
theorem transition_bijective_of_isUnit [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O K] {c : O} (hc : c ∈ IsLocalRing.maximalIdeal O)
    (hcu : IsUnit (algebraMap O R c)) {Λ' Λ : D.Lattice} (h : Λ' ≤ Λ) :
    Function.Bijective (P.transition h) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · -- here `R = 0`
    have := isUnit_zero_iff.1 (_root_.map_zero (algebraMap O R) ▸ hcu)
    have := subsingleton_of_zero_eq_one this
    have (L : D.Lattice) : Subsingleton (P.obj L) := Module.subsingleton R _
    exact Function.bijective_of_subsingleton' _
  obtain ⟨b₀, hb₀⟩ := exists_normalizer_eq_algebraMap D hc0
  obtain ⟨n, hbΛ⟩ := Lattice.exists_pow_smul_le_of_mem_maximalIdeal hc hb₀ Λ Λ'
  have hb : (((b₀ ^ n : D.normalizer) : Bˣ) : B) = algebraMap O B (c ^ n) := by simp [hb₀]
  generalize b₀ ^ n = b at hbΛ hb
  have hu : IsUnit (algebraMap O R (c ^ n)) := by
    rw [map_pow]
    exact hcu.pow n
  have hmap {L : D.Lattice} (hL : b • L ≤ L) (x : P.obj L) :
      P.map b hL x = algebraMap O R (c ^ n) • x := by
    rw [P.map_eq_transition_periodicity, P.transition_periodicity_algebraMap b _ hb]
  have hΛ' : b • Λ' ≤ Λ' := ((Lattice.smul_le_smul_iff b).2 h).trans hbΛ
  refine ⟨fun x y hxy ↦ hu.smul_left_cancel.1 ?_, fun x ↦ ?_⟩
  · have key (z : P.obj Λ') : P.map b hbΛ (P.transition h z) = P.map b hΛ' z := by
      rw [P.transition_apply, P.map_map _ _ _ _ (by simpa using hΛ')]
      simp only [mul_one]
    rw [← hmap hΛ', ← hmap hΛ', ← key, ← key, hxy]
  · obtain ⟨u, hu⟩ := hu
    have hy : P.transition h (P.map b hbΛ x) = (u : R) • x := by
      rw [hu, ← hmap (hbΛ.trans h), P.transition_apply,
        P.map_map _ _ _ _ (by simpa using hbΛ.trans h)]
      simp only [one_mul]
    refine ⟨(↑u⁻¹ : R) • P.map b hbΛ x, ?_⟩
    rw [map_smul, hy, smul_smul, u.inv_mul, one_smul]

/-- The cokernel of the transition map `M_Λ' → M_Λ` of a periodic system, as a representation of
`O_B`. -/
noncomputable abbrev quotient {Λ' Λ : D.Lattice} (h : Λ' ≤ Λ) :
    Representation R D.order (P.obj Λ ⧸ (P.transition h).range.toSubmodule) :=
  (P.transition h).range.quotient

end Transition

section OfTransition

variable (obj : D.Lattice → Type w) [∀ Λ, AddCommGroup (obj Λ)] [∀ Λ, Module R (obj Λ)]
  (action : ∀ Λ, D.order →+* Module.End R (obj Λ))
  (action_algebraMap : ∀ Λ (c : O) (m : obj Λ),
    action Λ (algebraMap O D.order c) m = algebraMap O R c • m)
  (t : ∀ {Λ Λ' : D.Lattice}, Λ ≤ Λ' → obj Λ →ₗ[R] obj Λ')
  (t_action : ∀ {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (a : D.order) (m : obj Λ),
    t h (action Λ a m) = action Λ' a (t h m))
  (t_t : ∀ {Λ Λ' Λ'' : D.Lattice} (h : Λ ≤ Λ') (h' : Λ' ≤ Λ'') (m : obj Λ),
    t h' (t h m) = t (h.trans h') m)
  (θ : ∀ (b : D.normalizer) (Λ : D.Lattice), obj Λ →ₗ[R] obj (b • Λ))
  (θ_action : ∀ (b : D.normalizer) (Λ : D.Lattice) (a : D.order) (m : obj Λ),
    θ b Λ (action Λ a m) = action (b • Λ) (D.order.conjAut b a) (θ b Λ m))
  (θ_t : ∀ (b : D.normalizer) {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (m : obj Λ),
    θ b Λ' (t h m) = t ((Lattice.smul_le_smul_iff b).2 h) (θ b Λ m))
  (θ_θ : ∀ (b c : D.normalizer) (Λ : D.Lattice) (m : obj Λ),
    θ c (b • Λ) (θ b Λ m) = t (mul_smul c b Λ).le (θ (c * b) Λ m))
  (t_θ : ∀ (b : D.normalizer) (a : D.order), ((b : Bˣ) : B) = a → ∀ {Λ : D.Lattice}
    (h : b • Λ ≤ Λ) (m : obj Λ), t h (θ b Λ m) = action Λ a m)

/-- A periodic system constructed from its transition maps `M_Λ → M_{Λ'}` and from its periodicity
maps `θ_b : M_Λ → M_{bΛ}`. The conditions are that the transition maps are functorial and linear
over `O_B`, that `θ_b` is semilinear for conjugation by `b`, commutes with the transition maps and
satisfies the cocycle condition, and that `θ_b` followed by the transition map `M_{bΛ} → M_Λ` is
multiplication by `b` when `b ∈ O_B`. -/
@[expose, simps]
def ofTransition : D.PeriodicSystem R where
  obj := obj
  action := action
  action_algebraMap := action_algebraMap
  map b Λ _ h := t h ∘ₗ θ b Λ
  map_action b Λ Λ' h a m := by simp [θ_action, t_action]
  map_map b c Λ Λ' Λ'' h h' h'' m := by simp [θ_t, θ_θ, t_t]
  map_eq_action b a hab Λ h m := t_θ b a hab h m

/-- The transition maps of a system constructed from transition maps `t` are the maps `t`. -/
@[simp]
theorem ofTransition_transition {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (m : obj Λ) :
    (ofTransition obj action action_algebraMap t t_action t_t θ θ_action θ_t θ_θ t_θ).transition
      h m = t h m := by
  have h₁ : (1 : D.normalizer) • Λ ≤ Λ := (one_smul D.normalizer Λ).le
  have key : t (h₁.trans h) (θ 1 Λ m) = t h m := by
    rw [← t_t h₁ h, t_θ 1 1 (by simp) h₁, _root_.map_one, one_apply_eq_self]
  refine (transition_apply _ h _).trans ?_
  -- The map lying over `1` is `t _ ∘ₗ θ 1 Λ` by `ofTransition_map`. The vector `m` is an element of
  -- `obj Λ`, which is `(ofTransition ..).obj Λ` by definition only, so `rw` does not apply here.
  exact key

/-- The periodicity isomorphisms of a system constructed from periodicity maps `θ` are the maps
`θ`. -/
@[simp]
theorem ofTransition_periodicity (b : D.normalizer) (Λ : D.Lattice) (m : obj Λ) :
    (ofTransition obj action action_algebraMap t t_action t_t θ θ_action θ_t θ_θ t_θ).periodicity
      b Λ m = θ b Λ m := by
  have key : t le_rfl (θ b Λ m) = θ b Λ m :=
    (ofTransition_transition obj action action_algebraMap t t_action t_t θ θ_action θ_t θ_θ t_θ
      le_rfl (θ b Λ m)).symm.trans (transition_refl _ _ _)
  refine (periodicity_apply _ b Λ _).trans ?_
  -- The map lying over `b` is `t _ ∘ₗ θ b Λ` by `ofTransition_map`, as in the previous proof.
  exact key

end OfTransition

/-- An isomorphism of periodic systems: a family of `R`-linear and `O_B`-linear isomorphisms
`M_Λ ≃ N_Λ` which commute with the maps lying over all the elements `b`. -/
@[ext]
structure Iso (P : PeriodicSystem.{u, w} D R) (Q : PeriodicSystem.{u, w'} D R) where
  /-- The isomorphism `M_Λ ≃ N_Λ`. -/
  equiv : ∀ Λ, (P.rep Λ).Equiv (Q.rep Λ)
  /-- The isomorphisms commute with the structure maps. -/
  equiv_map : ∀ (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ') (m : P.obj Λ),
    equiv Λ' (P.map b h m) = Q.map b h (equiv Λ m)

namespace Iso

variable {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
  {T : PeriodicSystem.{u, w''} D R}

attribute [simp] equiv_map

/-- The components of an isomorphism of periodic systems are linear over `O_B`. -/
@[simp]
theorem equiv_action (e : P.Iso Q) (Λ : D.Lattice) (a : D.order) (m : P.obj Λ) :
    e.equiv Λ (P.action Λ a m) = Q.action Λ a (e.equiv Λ m) := by
  simpa only [rep_apply, Representation.Equiv.coe_toIntertwiningMap] using
    (e.equiv Λ).toIntertwiningMap.isIntertwining _ _ a m

/-- An isomorphism of periodic systems commutes with the transition maps. -/
@[simp]
theorem equiv_transition (e : P.Iso Q) {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (m : P.obj Λ) :
    e.equiv Λ' (P.transition h m) = Q.transition h (e.equiv Λ m) := by
  simp only [transition_apply, e.equiv_map]

/-- An isomorphism of periodic systems commutes with the periodicity isomorphisms. -/
@[simp]
theorem equiv_periodicity (e : P.Iso Q) (b : D.normalizer) (Λ : D.Lattice) (m : P.obj Λ) :
    e.equiv (b • Λ) (P.periodicity b Λ m) = Q.periodicity b Λ (e.equiv Λ m) := by
  simp only [periodicity_apply, e.equiv_map]

/-- A family of isomorphisms which commutes with the transition maps and with the periodicity
isomorphisms is an isomorphism of periodic systems. -/
@[expose, simps]
def ofTransition (equiv : ∀ Λ, (P.rep Λ).Equiv (Q.rep Λ))
    (equiv_transition : ∀ {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (m : P.obj Λ),
      equiv Λ' (P.transition h m) = Q.transition h (equiv Λ m))
    (equiv_periodicity : ∀ (b : D.normalizer) (Λ : D.Lattice) (m : P.obj Λ),
      equiv (b • Λ) (P.periodicity b Λ m) = Q.periodicity b Λ (equiv Λ m)) : P.Iso Q where
  equiv := equiv
  equiv_map b Λ Λ' h m := by
    rw [map_eq_transition_periodicity, map_eq_transition_periodicity, equiv_transition,
      equiv_periodicity]

/-- The identity isomorphism of a periodic system. -/
@[expose, simps]
def refl (P : PeriodicSystem.{u, w} D R) : P.Iso P where
  equiv Λ := .refl (P.rep Λ)
  equiv_map b Λ Λ' h m := by simp

/-- The inverse of an isomorphism of periodic systems. -/
@[expose, simps]
def symm (e : P.Iso Q) : Q.Iso P where
  equiv Λ := (e.equiv Λ).symm
  equiv_map b Λ Λ' h m := (e.equiv Λ').injective <| by simp [e.equiv_map]

/-- The composite of two isomorphisms of periodic systems. -/
@[expose, simps]
def trans (e : P.Iso Q) (e' : Q.Iso T) : P.Iso T where
  equiv Λ := (e.equiv Λ).trans (e'.equiv Λ)
  equiv_map b Λ Λ' h m := by simp [e.equiv_map, e'.equiv_map]

@[simp]
theorem symm_symm (e : P.Iso Q) : e.symm.symm = e :=
  rfl

@[simp]
theorem refl_symm : (refl P).symm = refl P :=
  rfl

@[simp]
theorem refl_trans (e : P.Iso Q) : (refl P).trans e = e :=
  rfl

@[simp]
theorem trans_refl (e : P.Iso Q) : e.trans (refl Q) = e :=
  rfl

/-- Composition of isomorphisms of periodic systems is associative. -/
@[simp]
theorem trans_assoc {U : PeriodicSystem.{u, w'''} D R} (e : P.Iso Q) (e' : Q.Iso T)
    (e'' : T.Iso U) : (e.trans e').trans e'' = e.trans (e'.trans e'') :=
  rfl

@[simp]
theorem symm_trans (e : P.Iso Q) (e' : Q.Iso T) : (e.trans e').symm = e'.symm.trans e.symm :=
  rfl

@[simp]
theorem self_trans_symm (e : P.Iso Q) : e.trans e.symm = refl P := by
  ext Λ m
  exact (e.equiv Λ).symm_apply_apply m

@[simp]
theorem symm_trans_self (e : P.Iso Q) : e.symm.trans e = refl Q := by
  ext Λ m
  exact (e.equiv Λ).apply_symm_apply m

@[simp]
theorem self_trans_symm_assoc (e : P.Iso Q) (e' : P.Iso T) : e.trans (e.symm.trans e') = e' := by
  rw [← trans_assoc, self_trans_symm, refl_trans]

@[simp]
theorem symm_trans_self_assoc (e : P.Iso Q) (e' : Q.Iso T) : e.symm.trans (e.trans e') = e' := by
  rw [← trans_assoc, symm_trans_self, refl_trans]

/-- The automorphisms of a periodic system form a group, with `(e * e') m = e (e' m)`. -/
instance : Group (P.Iso P) where
  mul e e' := e'.trans e
  one := refl P
  inv := symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel e := by
    ext Λ m
    exact (e.equiv Λ).symm_apply_apply m

@[simp]
theorem one_equiv_apply (Λ : D.Lattice) (m : P.obj Λ) : (1 : P.Iso P).equiv Λ m = m :=
  (rfl)

@[simp]
theorem mul_equiv_apply (e e' : P.Iso P) (Λ : D.Lattice) (m : P.obj Λ) :
    (e * e').equiv Λ m = e.equiv Λ (e'.equiv Λ m) :=
  (rfl)

@[simp]
theorem inv_equiv (e : P.Iso P) (Λ : D.Lattice) : e⁻¹.equiv Λ = (e.equiv Λ).symm :=
  (rfl)

theorem mul_def (e e' : P.Iso P) : e * e' = e'.trans e :=
  (rfl)

theorem one_def : (1 : P.Iso P) = refl P :=
  (rfl)

theorem inv_def (e : P.Iso P) : e⁻¹ = e.symm :=
  (rfl)

/-- Isomorphic periodic systems have isomorphic cokernels of transition maps. -/
noncomputable def quotientEquiv (e : P.Iso Q) {Λ' Λ : D.Lattice} (h : Λ' ≤ Λ) :
    (P.quotient h).Equiv (Q.quotient h) :=
  (P.transition h).quotientRangeCongr (Q.transition h) (e.equiv Λ') (e.equiv Λ)
    (e.equiv_transition h)

@[simp]
theorem quotientEquiv_mk (e : P.Iso Q) {Λ' Λ : D.Lattice} (h : Λ' ≤ Λ) (m : P.obj Λ) :
    e.quotientEquiv h (Submodule.Quotient.mk m) = Submodule.Quotient.mk (e.equiv Λ m) :=
  Representation.IntertwiningMap.quotientRangeCongr_mk ..

@[simp]
theorem quotientEquiv_symm_mk (e : P.Iso Q) {Λ' Λ : D.Lattice} (h : Λ' ≤ Λ) (m : Q.obj Λ) :
    (e.quotientEquiv h).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk ((e.equiv Λ).symm m) :=
  Representation.IntertwiningMap.quotientRangeCongr_symm_mk ..

/-- An isomorphism `e : P ≃ Q` of periodic systems identifies their groups of automorphisms, by
`f ↦ e ∘ f ∘ e⁻¹`. -/
def autCongr (e : P.Iso Q) : P.Iso P ≃* Q.Iso Q where
  toFun f := e.symm.trans (f.trans e)
  invFun f := e.trans (f.trans e.symm)
  left_inv f := by simp
  right_inv f := by simp
  map_mul' f f' := by simp [mul_def]

@[simp]
theorem autCongr_apply (e : P.Iso Q) (f : P.Iso P) : e.autCongr f = e.symm.trans (f.trans e) :=
  (rfl)

@[simp]
theorem autCongr_refl : (refl P).autCongr = .refl (P.Iso P) :=
  MulEquiv.ext fun f ↦ by simp

@[simp]
theorem autCongr_symm (e : P.Iso Q) : e.autCongr.symm = e.symm.autCongr :=
  MulEquiv.ext fun f ↦ e.autCongr.injective <| by simp

@[simp]
theorem autCongr_trans (e : P.Iso Q) (e' : Q.Iso T) :
    e.autCongr.trans e'.autCongr = (e.trans e').autCongr :=
  MulEquiv.ext fun f ↦ by simp

end Iso

section BaseChange

variable (P : PeriodicSystem.{u, w} D R) (S : Type v) [CommRing S] [Algebra O S] [Algebra R S]
  [IsScalarTower O R S]

/-- The extension of scalars `Λ ↦ S ⊗ M_Λ` of a periodic system along a map `R → S` of
`O`-algebras. -/
-- The equation for `map` is not a simp lemma: its right-hand side is a map between tensor products,
-- to which the lemmas about periodic systems do not apply.
@[expose, simps obj, simps -isSimp map]
noncomputable def baseChange : D.PeriodicSystem S where
  obj Λ := S ⊗[R] P.obj Λ
  -- The action is `(P.rep Λ).baseChange S`, with additivity. Each equation below is stated between
  -- linear maps `f` and `g` on the tensor product `S ⊗[R] P.obj Λ`, in terms of this
  -- representation, so that it can be checked on the tensors `1 ⊗ₜ m`.
  action Λ :=
    { toMonoidHom := (P.rep Λ).baseChange S
      map_zero' := by simp [Representation.baseChange_apply]
      map_add' a a' := by simp [Representation.baseChange_apply, LinearMap.baseChange_add] }
  action_algebraMap Λ c := LinearMap.congr_fun
      (f := (P.rep Λ).baseChange S (algebraMap O D.order c))
      (g := algebraMap O S c • LinearMap.id) <| by
    ext m
    simp [Representation.baseChange_apply, P.action_algebraMap,
      IsScalarTower.algebraMap_apply O R S]
  map b _ _ h := (P.map b h).baseChange S
  map_action b Λ Λ' h a := LinearMap.congr_fun
      (f := (P.map b h).baseChange S ∘ₗ (P.rep Λ).baseChange S a)
      (g := (P.rep Λ').baseChange S (D.order.conjAut b a) ∘ₗ
        (P.map b h).baseChange S) <| by
    ext m
    simp [Representation.baseChange_apply, P.map_action]
  map_map b c Λ Λ' Λ'' h h' h'' := LinearMap.congr_fun
      (f := (P.map c h').baseChange S ∘ₗ (P.map b h).baseChange S) <| by
    ext m
    simp [P.map_map b c h h' h'']
  map_eq_action b a hab Λ h := LinearMap.congr_fun <| by
    ext m
    simp [Representation.baseChange_apply, P.map_eq_action b a hab]

/-- The modules of an extension of scalars are finitely generated if the original modules are. -/
instance finite_baseChange_obj (Λ : D.Lattice) [Module.Finite R (P.obj Λ)] :
    Module.Finite S ((P.baseChange S).obj Λ) :=
  -- The module `(P.baseChange S).obj Λ` is `S ⊗[R] P.obj Λ` by definition (`baseChange_obj`).
  inferInstanceAs (Module.Finite S (S ⊗[R] P.obj Λ))

/-- The representation of `O_B` on a module of the extension of scalars of a periodic system is the
extension of scalars of the representation on the original module. -/
theorem baseChange_rep (Λ : D.Lattice) : (P.baseChange S).rep Λ = (P.rep Λ).baseChange S :=
  -- The action on `P.baseChange S` is defined from this representation.
  rfl

theorem baseChange_action (Λ : D.Lattice) (a : D.order) :
    (P.baseChange S).action Λ a = (P.action Λ a).baseChange S :=
  -- The left-hand side is `(P.rep Λ).baseChange S a` by `baseChange_rep`.
  Representation.baseChange_apply (P.rep Λ) a

/-- The action of `O_B` on the extension of scalars of a periodic system. -/
@[simp]
theorem baseChange_action_tmul (Λ : D.Lattice) (a : D.order) (s : S) (m : P.obj Λ) :
    (P.baseChange S).action Λ a (s ⊗ₜ[R] m) = s ⊗ₜ[R] P.action Λ a m :=
  -- The module `(P.baseChange S).obj Λ` is `S ⊗[R] P.obj Λ` by definition (`baseChange_obj`).
  (LinearMap.congr_fun (P.baseChange_action S Λ a) (s ⊗ₜ[R] m)).trans (LinearMap.baseChange_tmul ..)

@[simp]
theorem baseChange_map_tmul (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ') (s : S)
    (m : P.obj Λ) : (P.baseChange S).map b h (s ⊗ₜ[R] m) = s ⊗ₜ[R] P.map b h m :=
  -- The structure map is `(P.map b h).baseChange S` by definition (`baseChange_map`).
  LinearMap.baseChange_tmul ..

variable {P S} in
/-- A linear map out of a module of the extension of scalars of a periodic system is determined by
its values on the tensors `1 ⊗ m`. -/
theorem baseChange_linearMap_ext {N : Type*} [AddCommMonoid N] [Module S N] {Λ : D.Lattice}
    {f g : (P.baseChange S).obj Λ →ₗ[S] N} (h : ∀ m : P.obj Λ, f (1 ⊗ₜ[R] m) = g (1 ⊗ₜ[R] m)) :
    f = g :=
  -- The module `(P.baseChange S).obj Λ` is `S ⊗[R] P.obj Λ` by definition (`baseChange_obj`).
  (TensorProduct.isBaseChange R (P.obj Λ) S).algHom_ext f g h

/-- The transition maps of the extension of scalars of a periodic system are the extensions of
scalars of the transition maps. -/
theorem toLinearMap_baseChange_transition {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') :
    ((P.baseChange S).transition h).toLinearMap = (P.transition h).toLinearMap.baseChange S :=
  -- Both sides are the structure map of `P.baseChange S` lying over `1`.
  (rfl)

@[simp]
theorem baseChange_transition_tmul {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (s : S) (m : P.obj Λ) :
    (P.baseChange S).transition h (s ⊗ₜ[R] m) = s ⊗ₜ[R] P.transition h m :=
  -- The module `(P.baseChange S).obj Λ` is `S ⊗[R] P.obj Λ` by definition (`baseChange_obj`). The
  -- tensor is an element of both, so the equation of linear maps is applied to it, not rewritten.
  (LinearMap.congr_fun (P.toLinearMap_baseChange_transition S h) (s ⊗ₜ[R] m)).trans
    (LinearMap.baseChange_tmul ..)

/-- The periodicity isomorphisms of the extension of scalars of a periodic system. -/
@[simp]
theorem baseChange_periodicity_tmul (b : D.normalizer) (Λ : D.Lattice) (s : S) (m : P.obj Λ) :
    (P.baseChange S).periodicity b Λ (s ⊗ₜ[R] m) = s ⊗ₜ[R] P.periodicity b Λ m :=
  -- The tensor lies in `(P.baseChange S).obj Λ` by definition (`baseChange_obj`), so the equations
  -- are composed, not rewritten.
  (periodicity_apply ..).trans <| (P.baseChange_map_tmul S b _ s m).trans <|
    congrArg (s ⊗ₜ[R] ·) (P.periodicity_apply b Λ m).symm

variable {P} in
/-- Isomorphisms of periodic systems extend along maps of base rings. -/
@[expose, simps -isSimp]
noncomputable def Iso.baseChange {Q : PeriodicSystem.{u, w'} D R} (e : P.Iso Q) :
    (P.baseChange S).Iso (Q.baseChange S) where
  -- The representations agree with `(P.rep Λ).baseChange S` and `(Q.rep Λ).baseChange S` by
  -- definition (`baseChange_rep`), and the square is checked on the tensors `1 ⊗ₜ m`.
  equiv Λ := (e.equiv Λ).baseChange S
  equiv_map b Λ Λ' h := LinearMap.congr_fun
      (f := ((e.equiv Λ').baseChange S).toLinearMap ∘ₗ (P.map b h).baseChange S)
      (g := (Q.map b h).baseChange S ∘ₗ ((e.equiv Λ).baseChange S).toLinearMap) <| by
    ext m
    simp [e.equiv_map]

variable {P} in
/-- The extension of scalars of an isomorphism of periodic systems is `s ⊗ m ↦ s ⊗ e m`. -/
@[simp]
theorem Iso.baseChange_equiv_tmul {Q : PeriodicSystem.{u, w'} D R} (e : P.Iso Q) (Λ : D.Lattice)
    (s : S) (m : P.obj Λ) : (e.baseChange S).equiv Λ (s ⊗ₜ[R] m) = s ⊗ₜ[R] e.equiv Λ m :=
  -- The component is `(e.equiv Λ).baseChange S` by definition (`Iso.baseChange_equiv`).
  (e.equiv Λ).baseChange_tmul S s m

/-- The map `M_Λ → S ⊗ M_Λ`, `m ↦ 1 ⊗ m`, into the extension of scalars of a periodic system. -/
noncomputable def toBaseChange (Λ : D.Lattice) :
    P.obj Λ →ₛₗ[algebraMap R S] (P.baseChange S).obj Λ :=
  -- The module `(P.baseChange S).obj Λ` is `S ⊗[R] P.obj Λ` by definition (`baseChange_obj`), here
  -- and below.
  mkSemilinear R S

theorem toBaseChange_apply (Λ : D.Lattice) (m : P.obj Λ) :
    P.toBaseChange S Λ m = 1 ⊗ₜ[R] m :=
  mkSemilinear_apply R S m

@[simp]
theorem toBaseChange_action (Λ : D.Lattice) (a : D.order) (m : P.obj Λ) :
    P.toBaseChange S Λ (P.action Λ a m) = (P.baseChange S).action Λ a (P.toBaseChange S Λ m) := by
  rw [toBaseChange_apply, toBaseChange_apply, baseChange_action_tmul]

@[simp]
theorem toBaseChange_map (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ') (m : P.obj Λ) :
    P.toBaseChange S Λ' (P.map b h m) = (P.baseChange S).map b h (P.toBaseChange S Λ m) := by
  rw [toBaseChange_apply, toBaseChange_apply, baseChange_map_tmul]

@[simp]
theorem toBaseChange_transition {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (m : P.obj Λ) :
    P.toBaseChange S Λ' (P.transition h m) =
      (P.baseChange S).transition h (P.toBaseChange S Λ m) := by
  rw [transition_apply, transition_apply, toBaseChange_map]

@[simp]
theorem toBaseChange_periodicity (b : D.normalizer) (Λ : D.Lattice) (m : P.obj Λ) :
    P.toBaseChange S (b • Λ) (P.periodicity b Λ m) =
      (P.baseChange S).periodicity b Λ (P.toBaseChange S Λ m) := by
  rw [periodicity_apply, periodicity_apply, toBaseChange_map]

theorem smul_toBaseChange (Λ : D.Lattice) (s : S) (m : P.obj Λ) :
    s • P.toBaseChange S Λ m = s ⊗ₜ[R] m := by
  rw [toBaseChange_apply]
  -- The scalar multiplication is that of `S ⊗[R] P.obj Λ` only by definition (`baseChange_obj`), so
  -- the equations are composed, not rewritten.
  exact (smul_tmul' s 1 m).trans (congrArg (· ⊗ₜ[R] m) (mul_one s))

variable {P S} in
/-- The module `S ⊗ M_Λ` is generated by the vectors `1 ⊗ m`. -/
@[elab_as_elim]
theorem baseChange_induction {Λ : D.Lattice} {motive : (P.baseChange S).obj Λ → Prop}
    (smul : ∀ (s : S) (m : P.obj Λ), motive (s • P.toBaseChange S Λ m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x : (P.baseChange S).obj Λ) : motive x :=
  -- The vector `x` lies in `S ⊗[R] P.obj Λ` by definition (`baseChange_obj`).
  TensorProduct.inductionOn (motive := motive) x
    (fun s m ↦ P.smul_toBaseChange S Λ s m ▸ smul s m) add

namespace Iso

variable {P} {Q : PeriodicSystem.{u, w'} D R} {T : PeriodicSystem.{u, w''} D R}

@[simp]
theorem baseChange_equiv_toBaseChange (e : P.Iso Q) (Λ : D.Lattice) (m : P.obj Λ) :
    (e.baseChange S).equiv Λ (P.toBaseChange S Λ m) = Q.toBaseChange S Λ (e.equiv Λ m) := by
  rw [toBaseChange_apply, toBaseChange_apply, baseChange_equiv_tmul]

@[simp]
theorem baseChange_equiv_symm_toBaseChange (e : P.Iso Q) (Λ : D.Lattice) (m : Q.obj Λ) :
    ((e.baseChange S).equiv Λ).symm (Q.toBaseChange S Λ m) =
      P.toBaseChange S Λ ((e.equiv Λ).symm m) :=
  ((e.baseChange S).equiv Λ).injective <| by simp

variable {S} in
/-- An isomorphism out of the extension of scalars of a periodic system is determined by its values
on the vectors `1 ⊗ m`. -/
@[ext high]
theorem ext_baseChange {Q : PeriodicSystem.{v, w'} D S} {e e' : (P.baseChange S).Iso Q}
    (h : ∀ Λ (m : P.obj Λ),
      e.equiv Λ (P.toBaseChange S Λ m) = e'.equiv Λ (P.toBaseChange S Λ m)) : e = e' := by
  refine Iso.ext <| funext fun Λ ↦ DFunLike.ext _ _ fun x ↦ ?_
  induction x using baseChange_induction with
  | smul s m => simp only [map_smul, h]
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp]
theorem baseChange_refl : (refl P).baseChange S = refl (P.baseChange S) := by
  ext Λ m
  simp

@[simp]
theorem baseChange_trans (e : P.Iso Q) (e' : Q.Iso T) :
    (e.trans e').baseChange S = (e.baseChange S).trans (e'.baseChange S) := by
  ext Λ m
  simp

@[simp]
theorem baseChange_symm (e : P.Iso Q) : e.symm.baseChange S = (e.baseChange S).symm := by
  have h : (e.baseChange S).trans (e.symm.baseChange S) = refl _ := by
    rw [← baseChange_trans, self_trans_symm, baseChange_refl]
  simpa using congrArg (e.baseChange S).symm.trans h

-- The group operations are `refl`, `trans` and `symm` by definition (`one_def`, `mul_def`,
-- `inv_def`).
@[simp]
theorem baseChange_one : (1 : P.Iso P).baseChange S = 1 :=
  baseChange_refl S

@[simp]
theorem baseChange_mul (e e' : P.Iso P) :
    (e * e').baseChange S = e.baseChange S * e'.baseChange S :=
  baseChange_trans S e' e

@[simp]
theorem baseChange_inv (e : P.Iso P) : e⁻¹.baseChange S = (e.baseChange S)⁻¹ :=
  baseChange_symm S e

end Iso

/-- Extension of scalars of a periodic system along the identity of `R` does not change it. -/
noncomputable def baseChangeSelfIso : (P.baseChange R).Iso P where
  -- The representation `(P.baseChange R).rep Λ` is `(P.rep Λ).baseChange R` by definition
  -- (`baseChange_rep`).
  equiv Λ := Representation.baseChangeSelfEquiv (P.rep Λ)
  equiv_map b Λ Λ' h := LinearMap.congr_fun
      (f := (Representation.baseChangeSelfEquiv (P.rep Λ')).toLinearMap ∘ₗ (P.map b h).baseChange R)
      (g := P.map b h ∘ₗ (Representation.baseChangeSelfEquiv (P.rep Λ)).toLinearMap) <| by
    ext m
    simp

/-- The isomorphism `R ⊗ M_Λ ≃ M_Λ` is the scalar multiplication. -/
@[simp]
theorem baseChangeSelfIso_equiv_tmul (Λ : D.Lattice) (r : R) (m : P.obj Λ) :
    P.baseChangeSelfIso.equiv Λ (r ⊗ₜ[R] m) = r • m :=
  -- The component is `Representation.baseChangeSelfEquiv` by definition, here and below.
  (P.rep Λ).baseChangeSelfEquiv_tmul r m

@[simp]
theorem baseChangeSelfIso_equiv_toBaseChange (Λ : D.Lattice) (m : P.obj Λ) :
    P.baseChangeSelfIso.equiv Λ (P.toBaseChange R Λ m) = m := by
  rw [toBaseChange_apply, baseChangeSelfIso_equiv_tmul, one_smul]

/-- The inverse of the isomorphism `R ⊗ M_Λ ≃ M_Λ` is `m ↦ 1 ⊗ m`. -/
@[simp]
theorem baseChangeSelfIso_equiv_symm_apply (Λ : D.Lattice) (m : P.obj Λ) :
    (P.baseChangeSelfIso.equiv Λ).symm m = P.toBaseChange R Λ m :=
  ((P.rep Λ).baseChangeSelfEquiv_symm_apply m).trans (P.toBaseChange_apply R Λ m).symm

/-- Extension of scalars of a periodic system in two steps `R → S → T` is extension of scalars along
the composite. -/
-- The equation for the components is not a simp lemma: it replaces them by equivalences of
-- representations, to which the lemmas about `toBaseChange` do not apply.
@[expose, simps -isSimp]
noncomputable def baseChangeTowerIso (T : Type*) [CommRing T] [Algebra O T] [Algebra R T]
    [Algebra S T] [IsScalarTower O R T] [IsScalarTower O S T] [IsScalarTower R S T] :
    ((P.baseChange S).baseChange T).Iso (P.baseChange T) where
  -- The representations agree with `((P.rep Λ).baseChange S).baseChange T` and
  -- `(P.rep Λ).baseChange T` by definition (`baseChange_rep`).
  equiv Λ := Representation.baseChangeTowerEquiv (P.rep Λ)
  equiv_map b Λ Λ' h := LinearMap.congr_fun
      (f := (Representation.baseChangeTowerEquiv (P.rep Λ')).toLinearMap ∘ₗ
        ((P.map b h).baseChange S).baseChange T)
      (g := (P.map b h).baseChange T ∘ₗ
        (Representation.baseChangeTowerEquiv (P.rep Λ)).toLinearMap) <| by
    ext m
    simp

/-- The isomorphism `T ⊗ (S ⊗ M_Λ) ≃ T ⊗ M_Λ` is `t ⊗ (s ⊗ m) ↦ s t ⊗ m`. -/
@[simp]
theorem baseChangeTowerIso_equiv_tmul (T : Type*) [CommRing T] [Algebra O T] [Algebra R T]
    [Algebra S T] [IsScalarTower O R T] [IsScalarTower O S T] [IsScalarTower R S T]
    (Λ : D.Lattice) (t : T) (s : S) (m : P.obj Λ) :
    (P.baseChangeTowerIso S T).equiv Λ (t ⊗ₜ[S] (s ⊗ₜ[R] m)) = (s • t) ⊗ₜ[R] m :=
  -- The component is `Representation.baseChangeTowerEquiv` by definition, here and below.
  Representation.baseChangeTowerEquiv_tmul ..

@[simp]
theorem baseChangeTowerIso_equiv_symm_tmul (T : Type*) [CommRing T] [Algebra O T] [Algebra R T]
    [Algebra S T] [IsScalarTower O R T] [IsScalarTower O S T] [IsScalarTower R S T]
    (Λ : D.Lattice) (t : T) (m : P.obj Λ) :
    ((P.baseChangeTowerIso S T).equiv Λ).symm (t ⊗ₜ[R] m) = t ⊗ₜ[S] (1 ⊗ₜ[R] m) :=
  Representation.baseChangeTowerEquiv_symm_tmul ..

-- By `baseChange_rep` the identity is an equivalence from `(P.baseChange S).rep Λ` to
-- `(P.rep Λ).baseChange S`. The two vectors in the square below therefore live in modules which
-- agree by definition, and the square is the equation `toLinearMap_baseChange_transition`.
/-- The cokernels of the transition maps of a periodic system commute with extension of scalars. -/
noncomputable def quotientBaseChangeEquiv {Λ' Λ : D.Lattice} (h : Λ' ≤ Λ) :
    ((P.baseChange S).quotient h).Equiv ((P.quotient h).baseChange S) :=
  (((P.baseChange S).transition h).quotientRangeCongr ((P.transition h).baseChange S) (.refl _)
    (.refl _) <| LinearMap.congr_fun <| (P.toLinearMap_baseChange_transition S h).trans
      (Representation.IntertwiningMap.toLinearMap_baseChange ..).symm).trans
    ((P.transition h).quotientRangeBaseChangeEquiv S)

@[simp]
theorem quotientBaseChangeEquiv_mk_tmul {Λ' Λ : D.Lattice} (h : Λ' ≤ Λ) (s : S) (m : P.obj Λ) :
    P.quotientBaseChangeEquiv S h (Submodule.Quotient.mk (s ⊗ₜ[R] m)) =
      s ⊗ₜ[R] Submodule.Quotient.mk m := by
  rw [quotientBaseChangeEquiv, Representation.Equiv.trans_apply]
  -- The first equivalence is induced by the identity from `(P.baseChange S).rep Λ` to
  -- `(P.rep Λ).baseChange S`, which agree by `baseChange_rep`. It fixes the class of `s ⊗ₜ m`, but
  -- the two types of this class differ syntactically, so the equation is composed, not rewritten.
  exact (congrArg _ (Representation.IntertwiningMap.quotientRangeCongr_mk ..)).trans
    (Representation.IntertwiningMap.quotientRangeBaseChangeEquiv_mk_tmul ..)

@[simp]
theorem quotientBaseChangeEquiv_symm_tmul_mk {Λ' Λ : D.Lattice} (h : Λ' ≤ Λ) (s : S)
    (m : P.obj Λ) :
    (P.quotientBaseChangeEquiv S h).symm (s ⊗ₜ[R] Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (s ⊗ₜ[R] m) :=
  (P.quotientBaseChangeEquiv S h).toLinearEquiv.symm_apply_eq.2
    (P.quotientBaseChangeEquiv_mk_tmul S h s m).symm

end BaseChange

end PeriodicSystem

end TauCeti.ELDatum
