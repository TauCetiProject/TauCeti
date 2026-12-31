/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
import TauCeti.GroupTheory.FiniteAbelian.Generators

/-!
# Extending homomorphisms from a subgroup of finite index of a commutative group

Let `H` be a subgroup of finite index of a commutative group `G`, and `φ : H →* M` a homomorphism
to a commutative group. If `φ` extends to `G`, then `φ (g ^ n)` is an `n`-th power in `M` whenever
`g ∈ G` satisfies `g ^ n ∈ H`. This necessary condition is also sufficient.

By the structure theorem, `G ⧸ H` is a product of cyclic groups of orders `n i`. Lift generators of
the factors to elements `b i` of `G` (`Subgroup.exists_lifts_basis_quotient`), and choose `m i ∈ M`
with `m i ^ n i = φ (b i ^ n i)`. The group `G` is a quotient of `H × ℤ ^ ι` through the `b i`, and
the homomorphism `H × ℤ ^ ι →* M` given by `φ` and the `m i` is trivial on the kernel.

## Main results

* `MonoidHom.exists_domRestrict_eq_iff`: a homomorphism on a subgroup `H` of finite index of a
  commutative group `G` extends to `G` if and only if it maps `g ^ n ∈ H` to an `n`-th power, for
  all `g ∈ G` and `n`.
-/

public section

namespace MonoidHom

variable {G M : Type*} [CommGroup G] [CommGroup M] {H : Subgroup G}

/-- **Extension of homomorphisms from a subgroup of finite index.** Let `H` be a subgroup of finite
index of a commutative group `G`. A homomorphism `φ` from `H` to a commutative group `M` extends to
`G` if and only if `φ (g ^ n)` is an `n`-th power in `M` for all `g ∈ G` and `n` with
`g ^ n ∈ H`. -/
theorem exists_domRestrict_eq_iff [Finite (G ⧸ H)] (φ : H →* M) :
    (∃ ψ : G →* M, ψ.domRestrict H = φ) ↔
      ∀ (n : ℕ) (g : G) (hg : g ^ n ∈ H), ∃ m : M, m ^ n = φ ⟨g ^ n, hg⟩ := by
  refine ⟨fun ⟨ψ, hψ⟩ n g hg ↦ ⟨ψ g, by rw [← hψ, domRestrict_apply, map_pow]⟩, fun h ↦ ?_⟩
  obtain ⟨ι, _, n, b, hbH, hgen, hdvd⟩ := H.exists_lifts_basis_quotient
  choose m hm using fun i ↦ h (n i) (b i) (hbH i)
  -- The homomorphisms from `H × ℤ ^ ι` to `G` and to `M` given by the `b i` and by the `m i`.
  let π : H × (ι → Multiplicative ℤ) →* G := H.subtype.coprod
    (∏ i, (zpowersHom G (b i)).comp (Pi.evalMonoidHom _ i))
  let θ : H × (ι → Multiplicative ℤ) →* M := φ.coprod
    (∏ i, (zpowersHom M (m i)).comp (Pi.evalMonoidHom _ i))
  have hπ (x) (k : ι → Multiplicative ℤ) : π (x, k) = x * ∏ i, b i ^ (k i).toAdd := by
    simp [π, prod_apply]
  have hθ (x) (k : ι → Multiplicative ℤ) : θ (x, k) = φ x * ∏ i, m i ^ (k i).toAdd := by
    simp [θ, prod_apply]
  have hsurj : Function.Surjective π := fun g ↦ by
    obtain ⟨x, k, rfl⟩ := hgen g
    exact ⟨(x, fun i ↦ .ofAdd (k i)), by simp [hπ]⟩
  have hker : π.ker ≤ θ.ker := by
    rintro ⟨x, k⟩ hx
    rw [mem_ker] at hx ⊢
    rw [hπ] at hx
    choose l hl using hdvd (fun i ↦ (k i).toAdd)
      (eq_inv_of_mul_eq_one_right hx ▸ inv_mem x.property)
    have hxl : x * ∏ i, (⟨b i ^ n i, hbH i⟩ : H) ^ l i = 1 :=
      Subtype.ext (by simpa [hl, zpow_mul] using hx)
    rw [hθ, ← map_one φ, ← hxl, map_mul, map_prod]
    simp [hl, zpow_mul, hm]
  refine ⟨π.liftOfSurjective hsurj ⟨θ, hker⟩, ext fun x ↦ ?_⟩
  have h₁ : π (x, 1) = x := by simp [hπ]
  have h₂ : θ (x, 1) = φ x := by simp [hθ]
  rw [domRestrict_apply, ← h₁, ← h₂]
  exact liftOfRightInverse_comp_apply _ _ _ _ _

end MonoidHom
