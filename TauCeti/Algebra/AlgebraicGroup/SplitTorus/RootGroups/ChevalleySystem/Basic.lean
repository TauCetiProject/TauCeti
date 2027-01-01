/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Rescale
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Chevalley systems of root groups

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `R`,
and let `x_i : 𝔾ₐ → G` be a system of root groups for `T` and a root datum `P`
(`TauCeti.SplitMaximalTorus.RootGroups`), with the Weyl elements
`n_i(u) = x_i(u) x_{-i}(-u⁻¹) x_i(u)`. Conjugation by `n_i(1)` maps the root group of `α_j` to the
root group of `s_i α_j`, but it need not respect the parametrizations. The `x_i` are a
**Chevalley system** if it does so up to signs: for all roots `α_i` and `α_j`,

`n_i(1) x_j(a) n_i(1)⁻¹ = x_{s_i j}(± a)`.

Rescaling the root groups of `α` and `-α` by `c` and `c⁻¹`, for one pair `±α` of roots, in general
destroys this property. For example, the standard root groups `a ↦ 1 + a E_{kl}` of `SL₃` over `ℚ`
are a Chevalley system, and they are no longer one if those of `±(α + β)`, for the simple roots `α`
and `β`, are rescaled by `2` and `1 / 2`.

The purpose of the definition is that a Chevalley system is determined up to signs by its root
groups for the roots of a base, and so by a pinning: if `n_i(1)` belongs to a simple root, then the
formula above computes `x_{s_i j}` from `x_j`, and every root is conjugate to a simple root under
the simple reflections. More generally, a homomorphism between groups with Chevalley systems which
matches the simple root groups and their coroots matches all root groups up to signs. In the other
direction, it suffices to check the condition for the simple reflections `s_i`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.IsChevalleySystem`: the root groups are a Chevalley system.
* `TauCeti.SplitMaximalTorus.RootGroups.signedPermSubgroup`: the group of the pairs of a point of
  `G` over `R` and a permutation of the roots, such that conjugation by the point permutes the
  parametrized root groups in this way, up to signs.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.isChevalleySystem_of_base`: Chevalley systems can be checked
  on the simple reflections.
* `TauCeti.SplitMaximalTorus.RootGroups.IsChevalleySystem.exists_rootPoints_eq_conj`: every root
  group is conjugate to a simple root group under a product of simple Weyl elements.
* `TauCeti.SplitMaximalTorus.RootGroups.IsChevalleySystem.exists_rootHom_comp_eq`: homomorphisms
  which match the simple root groups match all root groups up to signs.
* `TauCeti.SplitMaximalTorus.RootGroups.IsChevalleySystem.isChevalleySystem_iff_exists_rescale_eq`:
  **uniqueness** of Chevalley systems with given simple root groups, up to signs.
* `TauCeti.SplitMaximalTorus.RootGroups.IsChevalleySystem.exists_rootPoints_eq`: two Chevalley
  systems with the same simple root vectors have the same root groups up to signs.
* `TauCeti.SplitMaximalTorus.RootGroups.IsChevalleySystem.baseChange`: base change.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, §6 (Chevalley systems).
* B. Conrad, *Reductive group schemes*, §6.1 (pinnings).
* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3.
-/

public section

open CategoryTheory TauCeti.AdditiveGroup WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)

/-- A sign times itself is `1` in every ring. -/
private theorem intCast_units_mul_self {A : Type*} [Ring A] (ε : ℤˣ) :
    ((ε : ℤ) : A) * ((ε : ℤ) : A) = 1 := by
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

section SignedPermutation

/-- The pairs of a rational point `n` of `G` and a permutation `σ` of the roots such that
`n x_j(a) n⁻¹ = x_{σ j}(± a)` for every root `α_j`, with a sign that depends only on `j`. -/
def signedPermSubgroup : Subgroup (WithConv (H →ₐ[R] R) × Equiv.Perm ι) where
  carrier := {p | ∀ j, ∃ ε : ℤˣ, ∀ (A : Type u) [CommRing A] [Algebra R A] (a : A),
    AlgHom.mapValue (Algebra.ofId R A) p.1 * D.rootPoints j (.ofAdd a) =
      D.rootPoints (p.2 j) (.ofAdd (((ε : ℤ) : A) * a)) * AlgHom.mapValue (Algebra.ofId R A) p.1}
  one_mem' j := ⟨1, fun A _ _ a ↦ by simp only [Prod.fst_one, Prod.snd_one, map_one]; simp⟩
  mul_mem' {p q} hp hq j := by
    obtain ⟨ε, hε⟩ := hq j
    obtain ⟨δ, hδ⟩ := hp (q.2 j)
    refine ⟨δ * ε, fun A _ _ a ↦ ?_⟩
    rw [Prod.fst_mul, Prod.snd_mul, Equiv.Perm.mul_apply, map_mul, mul_assoc, hε, ← mul_assoc, hδ,
      mul_assoc, Units.val_mul, Int.cast_mul, mul_assoc]
  inv_mem' {p} hp j := by
    obtain ⟨ε, hε⟩ := hp (p.2.symm j)
    refine ⟨ε, fun A _ _ a ↦ ?_⟩
    have h := hε A (((ε : ℤ) : A) * a)
    rw [Equiv.apply_symm_apply, ← mul_assoc, intCast_units_mul_self, one_mul] at h
    rw [Prod.fst_inv, Prod.snd_inv, Equiv.Perm.inv_def, map_inv, inv_mul_eq_iff_eq_mul,
      ← mul_assoc, h, mul_inv_cancel_right]

/-- Membership in `signedPermSubgroup`. -/
theorem mem_signedPermSubgroup_iff {n : WithConv (H →ₐ[R] R)} {σ : Equiv.Perm ι} :
    (n, σ) ∈ D.signedPermSubgroup ↔ ∀ j, ∃ ε : ℤˣ,
      ∀ (A : Type u) [CommRing A] [Algebra R A] (a : A),
        AlgHom.mapValue (Algebra.ofId R A) n * D.rootPoints j (.ofAdd a) =
          D.rootPoints (σ j) (.ofAdd (((ε : ℤ) : A) * a)) *
            AlgHom.mapValue (Algebra.ofId R A) n :=
  .rfl

variable {D}

/-- An element of `signedPermSubgroup` permutes the root groups up to signs on points with values
in the algebras of every universe. -/
theorem exists_mul_rootPoints_of_mem_signedPermSubgroup {n : WithConv (H →ₐ[R] R)}
    {σ : Equiv.Perm ι} (h : (n, σ) ∈ D.signedPermSubgroup) (j : ι) : ∃ ε : ℤˣ,
      ∀ (A : Type*) [CommRing A] [Algebra R A] (a : A),
        AlgHom.mapValue (Algebra.ofId R A) n * D.rootPoints j (.ofAdd a) =
          D.rootPoints (σ j) (.ofAdd (((ε : ℤ) : A) * a)) *
            AlgHom.mapValue (Algebra.ofId R A) n := by
  obtain ⟨ε, hε⟩ := D.mem_signedPermSubgroup_iff.mp h j
  refine ⟨ε, fun A _ _ a ↦ ?_⟩
  -- Specialize the variable of `R[X]` to `a`.
  have hn : AlgHom.mapValue (Polynomial.aeval (R := R) a)
      (AlgHom.mapValue (Algebra.ofId R (Polynomial R)) n) =
        AlgHom.mapValue (Algebra.ofId R A) n := by
    simp only [AlgHom.mapValue_apply, ← AlgHom.comp_assoc]
    congr 2
    exact Subsingleton.elim _ _
  simpa only [map_mul, mapValue_rootPoints, hn, Polynomial.aeval_X, map_intCast] using
    congrArg (AlgHom.mapValue (Polynomial.aeval (R := R) a)) (hε (Polynomial R) .X)

end SignedPermutation

/-- **Chevalley systems.** A system of root groups `x_i` is a Chevalley system if for all roots
`α_i` and `α_j` there is a sign `ε` with `n_i(1) x_j(a) n_i(1)⁻¹ = x_{s_i j}(ε a)`, for all points
`a` with values in the `R`-algebras in the universe of `R`. For the other universes see
`IsChevalleySystem.exists_weylElement_mul_rootPoints`. -/
def IsChevalleySystem : Prop :=
  ∀ i j, ∃ ε : ℤˣ, ∀ (A : Type u) [CommRing A] [Algebra R A] (a : A),
    D.weylElement i (1 : Aˣ) * D.rootPoints j (.ofAdd a) =
      D.rootPoints (P.reflectionPerm i j) (.ofAdd (((ε : ℤ) : A) * a)) * D.weylElement i 1

/-- The defining condition of a Chevalley system. -/
theorem isChevalleySystem_iff : D.IsChevalleySystem ↔
    ∀ i j, ∃ ε : ℤˣ, ∀ (A : Type u) [CommRing A] [Algebra R A] (a : A),
      D.weylElement i (1 : Aˣ) * D.rootPoints j (.ofAdd a) =
        D.rootPoints (P.reflectionPerm i j) (.ofAdd (((ε : ℤ) : A) * a)) * D.weylElement i 1 :=
  .rfl

/-- The value over `A` of a rational Weyl element. -/
private theorem mapValue_ofId_weylElement (i : ι) (A : Type*) [CommRing A] [Algebra R A] (u : Rˣ) :
    AlgHom.mapValue (Algebra.ofId R A) (D.weylElement i u) =
      D.weylElement i (Units.map (algebraMap R A : R →* A) u) :=
  D.mapValue_weylElement _ i u

/-- The Weyl element `n_i(1)` over `A` comes from the rational Weyl element. -/
private theorem mapValue_ofId_weylElement_one (i : ι) (A : Type*) [CommRing A] [Algebra R A] :
    AlgHom.mapValue (Algebra.ofId R A) (D.weylElement i (1 : Rˣ)) = D.weylElement i (1 : Aˣ) := by
  rw [mapValue_ofId_weylElement, map_one]

/-- The root groups are a Chevalley system if and only if conjugation by each `n_i(1)` permutes them
up to signs through the reflection `s_i`, in the sense of `signedPermSubgroup`. -/
theorem isChevalleySystem_iff_forall_mem :
    D.IsChevalleySystem ↔
      ∀ i, (D.weylElement i (1 : Rˣ), P.reflectionPerm i) ∈ D.signedPermSubgroup := by
  simp only [IsChevalleySystem, mem_signedPermSubgroup_iff, mapValue_ofId_weylElement_one]

/-- **Weyl elements of conjugate roots.** If `n_i(1) x_j(a) n_i(1)⁻¹ = x_{s_i j}(c a)` for a unit
`c`, then `n_i(1) n_j(u) n_i(1)⁻¹ = n_{s_i j}(c u)`. -/
theorem weylElement_mul_weylElement_mul_inv {i j : ι} {c : Rˣ}
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : A),
      D.weylElement i (1 : Aˣ) * D.rootPoints j (.ofAdd a) =
        D.rootPoints (P.reflectionPerm i j) (.ofAdd (algebraMap R A c * a)) * D.weylElement i 1)
    {A : Type*} [CommRing A] [Algebra R A] (u : Aˣ) :
    D.weylElement i (1 : Aˣ) * D.weylElement j u * (D.weylElement i 1)⁻¹ =
      D.weylElement (P.reflectionPerm i j) (Units.map (algebraMap R A : R →* A) c * u) := by
  rw [← mapValue_ofId_weylElement_one, ← HopfAlgebra.mapDomain_pointConjugationBialgEquiv]
  refine D.mapDomain_weylElement D ?_ (BialgHom.eq_scaleBialgHom_comp_iff.mpr fun B _ _ b ↦ ?_) u
  · rw [← BialgHom.conjCocharacter_def, conjCocharacter_cocharacter_weylElement,
      P.coroot_reflectionPerm]
  · rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      HopfAlgebra.mapDomain_pointConjugationBialgEquiv, mapValue_ofId_weylElement_one,
      mul_inv_eq_iff_eq_mul, ← rootPoints_ofAdd, ← rootPoints_ofAdd, h]

variable {D}

/-- In a Chevalley system the relation `n_i(1) x_j(a) n_i(1)⁻¹ = x_{s_i j}(± a)` holds on the points
with values in the algebras of every universe, with a sign that depends only on `i` and `j`. -/
theorem IsChevalleySystem.exists_weylElement_mul_rootPoints (hD : D.IsChevalleySystem) (i j : ι) :
    ∃ ε : ℤˣ, ∀ (A : Type*) [CommRing A] [Algebra R A] (a : A),
      D.weylElement i (1 : Aˣ) * D.rootPoints j (.ofAdd a) =
        D.rootPoints (P.reflectionPerm i j) (.ofAdd (((ε : ℤ) : A) * a)) * D.weylElement i 1 := by
  simpa only [mapValue_ofId_weylElement_one] using
    exists_mul_rootPoints_of_mem_signedPermSubgroup (D.isChevalleySystem_iff_forall_mem.mp hD i) j

/-- The Weyl elements `n_i(1)` and `n_i(-1)` are inverse to each other, so both or none of them
permute the root groups up to signs. -/
private theorem weylElement_sign_mem {i : ι}
    (h : (D.weylElement i (1 : Rˣ), P.reflectionPerm i) ∈ D.signedPermSubgroup) (ε : ℤˣ) :
    (D.weylElement i (Units.map (Int.castRingHom R : ℤ →* R) ε), P.reflectionPerm i) ∈
      D.signedPermSubgroup := by
  obtain rfl | rfl := Int.units_eq_one_or ε
  · rwa [map_one]
  · have h' := inv_mem h
    rw [Prod.inv_mk, weylElement_inv, RootPairing.reflectionPerm_inv] at h'
    convert h' using 3
    ext
    simp

/-- **Chevalley systems can be checked on the simple reflections.** Let `b` be a base of the finite
root datum. If `n_i(1) x_j(a) n_i(1)⁻¹ = x_{s_i j}(± a)` for the members `i` of `b` and all roots
`α_j`, then the root groups are a Chevalley system. -/
theorem isChevalleySystem_of_base [Finite ι] (b : P.Base)
    (h : ∀ i ∈ b.support, ∀ j, ∃ ε : ℤˣ, ∀ (A : Type u) [CommRing A] [Algebra R A] (a : A),
      D.weylElement i (1 : Aˣ) * D.rootPoints j (.ofAdd a) =
        D.rootPoints (P.reflectionPerm i j) (.ofAdd (((ε : ℤ) : A) * a)) * D.weylElement i 1) :
    D.IsChevalleySystem := by
  have := b.isReduced
  have hb (i : ι) (hi : i ∈ b.support) :
      (D.weylElement i (1 : Rˣ), P.reflectionPerm i) ∈ D.signedPermSubgroup := by
    simpa only [mem_signedPermSubgroup_iff, mapValue_ofId_weylElement_one] using h i hi
  refine D.isChevalleySystem_iff_forall_mem.mpr fun i ↦ ?_
  induction i using b.induction_simple_reflect with
  | h₁ i hi => exact hb i hi
  | h₂ i k hi hk =>
    -- The Weyl element of `s_k α_i` is conjugate to `n_i(± 1)` under `n_k(1)`.
    obtain ⟨ε, hε⟩ := h k hk i
    have hconj := D.weylElement_mul_weylElement_mul_inv (i := k) (j := i)
      (c := Units.map (Int.castRingHom R : ℤ →* R) ε) (fun A _ _ a ↦ by simpa using hε A a)
      (Units.map (Int.castRingHom R : ℤ →* R) ε)
    have hσ : P.reflectionPerm (P.reflectionPerm k i) =
        P.reflectionPerm k * P.reflectionPerm i * (P.reflectionPerm k)⁻¹ := by
      ext j
      apply P.root.injective
      simp [P.reflection_reflectionPerm]
    have hmem := mul_mem (mul_mem (hb k hk) (weylElement_sign_mem hi ε)) (inv_mem (hb k hk))
    rw [Prod.inv_mk, Prod.mk_mul_mk, Prod.mk_mul_mk, hconj, ← hσ] at hmem
    convert hmem using 3
    ext
    simp [intCast_units_mul_self]

section Hom

variable {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L] {r' : ℕ} {ι' Y' : Type*}
  [AddCommGroup Y'] {T' : SplitMaximalTorus R L r'} {Q : RootDatum ι' (ULift.{u} (Fin r') →₀ ℤ) Y'}
  {D' : T'.RootGroups Q} {f : L →ₐc[R] H}

/-- **A homomorphism which matches the simple root groups and simple coroots of two Chevalley
systems matches all root groups up to signs.** The coroots cannot be omitted: conjugation by a point
of the root group of the highest root fixes the simple root groups, but not the opposite ones. -/
theorem IsChevalleySystem.exists_rootHom_comp_eq [Finite ι] (hD : D.IsChevalleySystem)
    (hD' : D'.IsChevalleySystem) (b : P.Base) {e : ι → ι'}
    (he : ∀ i ∈ b.support, ∀ j, e (P.reflectionPerm i j) = Q.reflectionPerm (e i) (e j))
    (hl : ∀ i ∈ b.support,
      (T.cocharacter P (P.coroot i)).comp f = T'.cocharacter Q (Q.coroot (e i)))
    (hx : ∀ i ∈ b.support, (D.rootHom i).hom.comp f = (D'.rootHom (e i)).hom) (j : ι) :
    ∃ ε : ℤˣ, (D.rootHom j).hom.comp f =
      (scaleBialgHom ((ε : ℤ) : R)).comp (D'.rootHom (e j)).hom := by
  have := b.isReduced
  induction j using b.induction_simple_reflect with
  | h₁ i hi => exact ⟨1, by simpa using hx i hi⟩
  | h₂ j k ih hk =>
    obtain ⟨ε, hε⟩ := ih
    obtain ⟨δ, hδ⟩ := hD k j
    obtain ⟨δ', hδ'⟩ := hD' (e k) (e j)
    refine ⟨δ' * (ε * δ), BialgHom.eq_scaleBialgHom_comp_iff.mpr fun A _ _ a ↦ ?_⟩
    have hn : f.mapDomain (D.weylElement k (1 : Aˣ)) = D'.weylElement (e k) 1 := by
      simpa using D.mapDomain_weylElement D' (c := 1) (hl k hk) (by simpa using hx k hk) (1 : Aˣ)
    have hj := BialgHom.eq_scaleBialgHom_comp_iff.mp hε A (((δ : ℤ) : A) * a)
    rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply, ← rootPoints_ofAdd, ← rootPoints_ofAdd,
      map_intCast] at hj
    have h := hδ A (((δ : ℤ) : A) * a)
    rw [← mul_assoc, intCast_units_mul_self, one_mul] at h
    have h' := congrArg f.mapDomain h
    rw [map_mul f.mapDomain, map_mul f.mapDomain, hn, hj, hδ', mul_left_inj] at h'
    rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply, ← rootPoints_ofAdd, ← rootPoints_ofAdd,
      he k hk, ← h', map_intCast]
    simp only [Units.val_mul, Int.cast_mul, mul_assoc]

/-- **Images of Chevalley systems.** Let `φ : G → G'` be a homomorphism which sends the root groups
`x_i` of a Chevalley system of `G` to the root groups `x'_{e(i)}` of a system of `G'`, for a
surjective map `e` of the roots compatible with the reflections. Then the `x'_k` are a Chevalley
system. -/
theorem IsChevalleySystem.of_rootHom_comp_eq (hD : D.IsChevalleySystem) {e : ι → ι'}
    (hsurj : Function.Surjective e)
    (he : ∀ i j, e (P.reflectionPerm i j) = Q.reflectionPerm (e i) (e j))
    (hx : ∀ i, (D.rootHom i).hom.comp f = (D'.rootHom (e i)).hom) : D'.IsChevalleySystem := by
  have hp (A : Type u) [CommRing A] [Algebra R A] (i : ι) (a : A) :
      f.mapDomain (D.rootPoints i (.ofAdd a)) = D'.rootPoints (e i) (.ofAdd a) := by
    rw [rootPoints_ofAdd, rootPoints_ofAdd, ← hx, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  refine hsurj.forall.mpr fun i ↦ hsurj.forall.mpr fun j ↦ ?_
  obtain ⟨ε, hε⟩ := hD i j
  refine ⟨ε, fun A _ _ a ↦ ?_⟩
  simpa only [weylElement_def, map_mul, hp, he] using congrArg f.mapDomain (hε A a)

end Hom

/-- **Changing the signs in a Chevalley system** gives a Chevalley system. -/
theorem IsChevalleySystem.rescale (hD : D.IsChevalleySystem) (ε : ι → ℤˣ)
    (hε : ∀ i, Units.map (Int.castRingHom R : ℤ →* R) (ε (P.reflectionPerm i i)) =
      (Units.map (Int.castRingHom R : ℤ →* R) (ε i))⁻¹) :
    (D.rescale (fun i ↦ Units.map (Int.castRingHom R : ℤ →* R) (ε i)) hε).IsChevalleySystem := by
  intro i j
  obtain ⟨δ, hδ⟩ := D.mem_signedPermSubgroup_iff.mp
    (weylElement_sign_mem (D.isChevalleySystem_iff_forall_mem.mp hD i) (ε i)) j
  refine ⟨ε (P.reflectionPerm i j) * (δ * ε j), fun A _ _ a ↦ ?_⟩
  have h := hδ A (((ε j : ℤ) : A) * a)
  rw [mapValue_ofId_weylElement] at h
  have hc (k : ι) : algebraMap R A (Units.map (Int.castRingHom R : ℤ →* R) (ε k)) =
      ((ε k : ℤ) : A) := by simp
  rw [rescale_weylElement, rescale_rootPoints, rescale_rootPoints, mul_one, hc, hc, h]
  simp only [Units.val_mul, Int.cast_mul, ← mul_assoc, intCast_units_mul_self, one_mul]

/-- **The root groups of a Chevalley system are conjugate to simple root groups.** For every root
`α_j` there are a simple root `α_i`, a product `n` of Weyl elements `n_k(1)` of simple roots and a
sign `ε` such that `x_j(a) = n x_i(ε a) n⁻¹`. -/
theorem IsChevalleySystem.exists_rootPoints_eq_conj [Finite ι] (hD : D.IsChevalleySystem)
    (b : P.Base) (j : ι) :
    ∃ i ∈ b.support, ∃ n ∈ Subgroup.closure ((D.weylElement · (1 : Rˣ)) '' b.support), ∃ ε : ℤˣ,
      ∀ (A : Type*) [CommRing A] [Algebra R A] (a : A),
        D.rootPoints j (.ofAdd a) = AlgHom.mapValue (Algebra.ofId R A) n *
          D.rootPoints i (.ofAdd (((ε : ℤ) : A) * a)) *
            (AlgHom.mapValue (Algebra.ofId R A) n)⁻¹ := by
  have := b.isReduced
  induction j using b.induction_simple_reflect with
  | h₁ i hi => exact ⟨i, hi, 1, one_mem _, 1, fun A _ _ a ↦ by simp only [map_one]; simp⟩
  | h₂ j k ih hk =>
    obtain ⟨i, hi, n, hn, ε, hε⟩ := ih
    obtain ⟨δ, hδ⟩ := hD.exists_weylElement_mul_rootPoints k j
    refine ⟨i, hi, D.weylElement k 1 * n, mul_mem (Subgroup.subset_closure ⟨k, hk, rfl⟩) hn, ε * δ,
      fun A _ _ a ↦ ?_⟩
    have h := hδ A (((δ : ℤ) : A) * a)
    rw [← mul_assoc, intCast_units_mul_self, one_mul, hε, ← mul_inv_eq_iff_eq_mul] at h
    rw [← h, map_mul (AlgHom.mapValue (Algebra.ofId R A)), mapValue_ofId_weylElement_one]
    simp only [mul_inv_rev, mul_assoc, Units.val_mul, Int.cast_mul]

section Unique

variable {D' : T.RootGroups P}

/-- **Uniqueness of Chevalley systems.** Let `D` be a Chevalley system and let `D'` be a system of
root groups for the same torus and root datum, with the same root groups for the roots of a base.
Then `D'` is a Chevalley system if and only if it is obtained from `D` by changing signs. -/
theorem IsChevalleySystem.isChevalleySystem_iff_exists_rescale_eq [Finite ι]
    (hD : D.IsChevalleySystem) (b : P.Base) (h : ∀ i ∈ b.support, D.rootHom i = D'.rootHom i) :
    D'.IsChevalleySystem ↔ ∃ (ε : ι → ℤˣ) (hε : _),
      D.rescale (fun i ↦ Units.map (Int.castRingHom R : ℤ →* R) (ε i)) hε = D' := by
  refine ⟨fun hD' ↦ ?_, fun ⟨ε, hε, h⟩ ↦ h ▸ hD.rescale ε hε⟩
  choose ε hε using hD'.exists_rootHom_comp_eq hD b (f := .id R H) (e := id) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ BialgHom.comp_id _) fun i hi ↦ by rw [BialgHom.comp_id, id, h i hi]
  have hc (i : ι) : (D'.rootHom i).hom = (scaleBialgHom
      (Units.map (Int.castRingHom R : ℤ →* R) (ε i) : R)).comp (D.rootHom i).hom :=
    (BialgHom.comp_id _).symm.trans ((hε i).trans (by simp))
  refine ⟨ε, fun i ↦ Units.ext (D.scaleBialgHom_comp_rootHom_injective (P.reflectionPerm i i) ?_),
    RootGroups.ext (funext fun i ↦ CommHopfAlgCat.hom_ext ((hom_rescale_rootHom ..).trans
      (hc i).symm))⟩
  exact (hc _).symm.trans <| (BialgHom.comp_id _).symm.trans <|
    D'.rootHom_opposite_comp_eq D (BialgHom.comp_id _) ((BialgHom.comp_id _).trans (hc i))

/-- **The root vectors of a base determine a Chevalley system up to signs.** If two Chevalley
systems for the same torus and root datum have the same root vectors `X_i` for the roots of a base,
then for every root `α_j` their root groups satisfy `x'_j(a) = x_j(± a)`. -/
theorem IsChevalleySystem.exists_rootPoints_eq
    [Module.Projective R (Bialgebra.CotangentSpace R H)] (hD : D.IsChevalleySystem)
    (hD' : D'.IsChevalleySystem) (b : P.Base)
    (h : ∀ i ∈ b.support, D.rootVector i = D'.rootVector i) (j : ι) :
    ∃ ε : ℤˣ, ∀ (A : Type*) [CommRing A] [Algebra R A] (a : A),
      D'.rootPoints j (.ofAdd a) = D.rootPoints j (.ofAdd (((ε : ℤ) : A) * a)) := by
  obtain hR | hR := subsingleton_or_nontrivial R
  · -- Over the zero ring there is only one point.
    refine ⟨1, fun A _ _ a ↦ ?_⟩
    have := Module.subsingleton R A
    exact ofConv_injective (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  have := b.isReduced
  obtain ⟨ε, hε, rfl⟩ := (hD.isChevalleySystem_iff_exists_rescale_eq b fun i hi ↦
    rootHom_eq_iff_rootVector_eq.mpr (h i hi)).mp hD'
  exact ⟨ε j, fun A _ _ a ↦ by simp⟩

end Unique

/-- **Base change of a Chevalley system** is a Chevalley system, along every map of rings. -/
theorem IsChevalleySystem.baseChange [Module.Projective R (Bialgebra.CotangentSpace R H)]
    (hD : D.IsChevalleySystem) (S : Type u) [CommRing S] [Algebra R S] :
    (D.baseChange S).IsChevalleySystem := by
  intro i j
  obtain ⟨ε, hε⟩ := hD i j
  refine ⟨ε, fun A _ _ a ↦ ?_⟩
  let _ : Algebra R A := Algebra.compHom A (algebraMap R S)
  have : IsScalarTower R S A := .of_algebraMap_eq fun _ ↦ rfl
  simpa only [map_mul, ← baseChange_rootPoints, ← baseChange_weylElement] using
    congrArg (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H)) (hε A a)

end TauCeti.SplitMaximalTorus.RootGroups
