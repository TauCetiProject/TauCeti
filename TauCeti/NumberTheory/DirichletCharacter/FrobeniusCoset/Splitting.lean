/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.FrobeniusCoset
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.RepresentationTheory.LinearCharacter.QuadraticCoset

/-!
# Splitting criteria for cyclotomic Frobenius cosets

The primitive character of a pullback detects inertia and reads the character on a Frobenius
coset. In particular, a split prime gives a coset in the character kernel. If a quadratic
character ramifies and detects all of the image of inertia at a prime, that image has order two.
-/

public section

open DirichletCharacter

namespace MonoidHom

variable {N : ℕ} {G : Type*} [Group G]

/-- A prime not dividing the cyclotomic level has trivial inertia in every quotient. -/
theorem cyclotomicInertia_eq_bot_of_not_dvd (f : (ZMod N)ˣ →* G) {p : ℕ}
    (hpN : ¬ p ∣ N) : f.cyclotomicInertia p = ⊥ := by
  have h : ordCompl[p] N = N := by
    by_cases hp : p.Prime
    · exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd N hp).mpr (Or.inr hpN)
    · exact Nat.ordCompl_of_not_prime N p hp
  have hred : ∀ {M : ℕ}, M = N → ∀ (hd : M ∣ N) (u : (ZMod N)ˣ),
      ZMod.unitsMap hd u = 1 → u = 1 := by
    rintro _ rfl hd u hu
    simpa using hu
  apply le_antisymm ?_ bot_le
  intro g hg
  obtain ⟨u, hu, rfl⟩ := f.mem_cyclotomicInertia_iff.mp hg
  simp [hred h _ u hu]

variable [NeZero N] {R : Type*} [CommRing R] [IsDomain R]

/-- A prime dividing the conductor of the pulled-back quadratic character has a nontrivial
inertia image. If every unit reducing to `1` on the prime-to-`d` part and killed by the pullback
also lies in `f.ker`, that image consists of the identity and one element with character `-1`. -/
theorem exists_coe_cyclotomicInertia_eq_pair (f : (ZMod N)ˣ →* G) (χ : G →* Rˣ)
    {d : ℕ} (hd : d.Prime) (hχ : χ * χ = 1)
    (hcond : d ∣ conductor (MulChar.ofUnitHom (χ.comp f)))
    (hker : (ZMod.unitsMap (Nat.ordCompl_dvd N d)).ker ⊓ (χ.comp f).ker ≤ f.ker) :
    ∃ σ : G, (f.cyclotomicInertia d : Set G) = {1, σ} ∧ χ σ = -1 ∧ χ σ ≠ 1 := by
  have hinj : Set.InjOn χ (f.cyclotomicInertia d : Set G) := by
    apply (Set.injOn_iff_map_eq_one χ (f.cyclotomicInertia d)).mpr
    intro g hg hχg
    obtain ⟨u, hu, rfl⟩ := f.mem_cyclotomicInertia_iff.mp hg
    exact f.mem_ker.mp (hker ⟨hu, hχg⟩)
  have hnot : ¬ f.cyclotomicInertia d ≤ χ.ker := fun h ↦
    ((f.not_dvd_conductor_ofUnitHom_comp_iff χ hd).mpr h) hcond
  obtain ⟨σ, hσ, hσne⟩ := Set.not_subset.mp hnot
  have hσne' : χ σ ≠ 1 := fun h ↦ hσne (χ.mem_ker.mpr h)
  have hσval := (χ.apply_eq_one_or_eq_neg_one_of_mul_self_eq_one hχ σ).resolve_left hσne'
  refine ⟨σ, Set.Subset.antisymm ?_ ?_, hσval, hσne'⟩
  · intro g hg
    rcases χ.apply_eq_one_or_eq_neg_one_of_mul_self_eq_one hχ g with h | h
    · have hg1 := hinj hg (f.cyclotomicInertia d).one_mem (h.trans χ.map_one.symm)
      simp [hg1]
    · simp [hinj hg hσ (h.trans hσval.symm)]
  · exact Set.insert_subset_iff.mpr
      ⟨(f.cyclotomicInertia d).one_mem, Set.singleton_subset_iff.mpr hσ⟩

/-- When the primitive character inducing the pullback takes value `1` at a prime, the image
of inertia and every element of its first Frobenius coset lie in the character kernel. -/
theorem cyclotomicInertia_le_ker_and_apply_eq_one_of_primitiveCharacter_apply_eq_one
    {A : Type*} [CommMonoidWithZero A]
    (f : (ZMod N)ˣ →* G) (χ : G →* Aˣ) {p : ℕ} (hp : p.Prime) {g : G}
    (hg : g ∈ f.frobeniusCoset hp 1)
    (h : primitiveCharacter (MulChar.ofUnitHom (χ.comp f)) (p : ℕ) = 1) :
    f.cyclotomicInertia p ≤ χ.ker ∧ χ g = 1 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨fun _ _ ↦ χ.mem_ker.mpr (Subsingleton.elim _ _), Subsingleton.elim _ _⟩
  have hI := (f.not_dvd_conductor_ofUnitHom_comp_iff χ hp).mp fun hdiv ↦
    zero_ne_one ((primitiveCharacter_apply_prime_eq_zero _ hp hdiv).symm.trans h)
  obtain ⟨u, hu, rfl⟩ := (f.mem_frobeniusCoset_iff hp).mp hg
  refine ⟨hI, Units.val_eq_one.mp ?_⟩
  rw [← f.primitiveCharacter_apply_pow_eq_of_le_ker χ hp hI hu, pow_one, h]

end MonoidHom
