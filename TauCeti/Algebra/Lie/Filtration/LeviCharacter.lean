/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Filtration.Eigenvalue

/-!
# Characters of the centralizer of a semisimple element

Let `h` be an element of a Lie algebra `L` for which `ad h` is diagonalizable with integer
eigenvalues. Its centralizer `L₀` is a Levi subalgebra if `L` is semisimple. A **Levi character**
(`TauCeti.IsLeviCharacter`) is a linear map on `L` that vanishes on `[L₀, L₀]` and on `[h, L]`. If
its values have no torsion, for instance over a field of characteristic zero, then it vanishes on
the eigenspaces of `ad h` for the nonzero eigenvalues, so that it is a character of `L₀` extended by
zero. It is then also a character of the parabolic subalgebra `L₀ ⊕ L₊`, where `L₊` is the sum of
the eigenspaces for the positive eigenvalues
(`TauCeti.IsLeviCharacter.apply_lie_eq_zero_of_mem_layer_zero`).

## Main definitions

* `TauCeti.IsLeviCharacter`: the linear maps that vanish on `[h, L]` and on the commutators of the
  centralizer of `h`.

## Main results

* `TauCeti.IsLeviCharacter.comp`: the composite of a Levi character with a linear map of its target
  is a Levi character.
* `TauCeti.IsLeviCharacter.apply_eq_zero`: a Levi character with values in a torsion-free module
  kills the eigenvectors of `ad h` for the nonzero eigenvalues.
* `TauCeti.IsLeviCharacter.apply_lie_eq_zero_of_mem_layer_zero`: a Levi character with values in a
  group without torsion kills the commutators of the elements of nonnegative weight.
-/

public section

open LieAlgebra

namespace TauCeti

/-- A linear map `β` on `L` is a **Levi character** for an element `h`, with `ad h` diagonalizable
with integer eigenvalues, if it vanishes on the image of `ad h` and on the commutators of the
centralizer of `h`. If `A` is torsion-free, then `β` is a character of the centralizer of `h`,
extended by zero to the eigenspaces of `ad h` for the nonzero eigenvalues
(`TauCeti.IsLeviCharacter.apply_eq_zero`). -/
structure IsLeviCharacter {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommMonoid A] [Module R A] (h : L) (β : L →ₗ[R] A) : Prop where
  /-- The eigenspaces of `ad h` at the integers span `L`. -/
  iSup_eigenspace_eq_top : ⨆ j : ℤ, (ad R L h).eigenspace (j : R) = ⊤
  /-- The map vanishes on the image of `ad h`. -/
  apply_lie_left_eq_zero : ∀ x : L, β ⁅h, x⁆ = 0
  /-- The map vanishes on the commutators of the centralizer of `h`. -/
  apply_lie_eq_zero : ∀ x y : L, ⁅h, x⁆ = 0 → ⁅h, y⁆ = 0 → β ⁅x, y⁆ = 0

namespace IsLeviCharacter

/-- The composite of a Levi character with a linear map of its target is a Levi character. -/
theorem comp {R L A A' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommMonoid A]
    [Module R A] [AddCommMonoid A'] [Module R A'] {h : L} {β : L →ₗ[R] A}
    (hβ : IsLeviCharacter h β) (f : A →ₗ[R] A') : IsLeviCharacter h (f ∘ₗ β) where
  iSup_eigenspace_eq_top := hβ.iSup_eigenspace_eq_top
  apply_lie_left_eq_zero x := by rw [LinearMap.comp_apply, hβ.apply_lie_left_eq_zero, map_zero]
  apply_lie_eq_zero x y hx hy := by
    rw [LinearMap.comp_apply, hβ.apply_lie_eq_zero x y hx hy, map_zero]

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup A] [Module R A]
  {h : L} {β : L →ₗ[R] A}

/-- A Levi character with values in a torsion-free module over a domain kills the eigenvectors of
nonzero weight. -/
theorem apply_eq_zero [IsDomain R] [Module.IsTorsionFree R A] (hβ : IsLeviCharacter h β) {j : R}
    (hj : j ≠ 0) {x : L} (hx : ⁅h, x⁆ = j • x) : β x = 0 := by
  have h0 := hβ.apply_lie_left_eq_zero x
  rw [hx, map_smul] at h0
  exact (smul_eq_zero_iff_right hj).1 h0

/-- A Levi character with values in a group without torsion kills the commutators of the elements of
nonnegative weight. -/
theorem apply_lie_eq_zero_of_mem_layer_zero [HasUniqueDiv A] (hβ : IsLeviCharacter h β) {x y : L}
    (hx : x ∈ (LieFiltration.ofEigenspaceAd R h).layer 0)
    (hy : y ∈ (LieFiltration.ofEigenspaceAd R h).layer 0) : β ⁅x, y⁆ = 0 := by
  have h1 {z : L} (hz : z ∈ (LieFiltration.ofEigenspaceAd R h).layer 1) : β z = 0 := by
    refine (LieFiltration.ofEigenspaceAd_layer_le_iff (p := LinearMap.ker β)).2
      (fun j hj z hz ↦ ?_) hz
    rw [Module.End.mem_eigenspace_iff, ad_apply] at hz
    rw [LinearMap.mem_ker, ← IsAddTorsionFree.zsmul_eq_zero_iff_right (by omega : j ≠ 0),
      ← Int.cast_smul_eq_zsmul R, ← map_smul, ← hz, hβ.apply_lie_left_eq_zero]
  rw [LieFiltration.ofEigenspaceAd_layer_eq_eigenspace_sup] at hx hy
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Submodule.mem_sup.1 hy
  have hF := LieFiltration.eigenspace_ad_zero_le_ofEigenspaceAd_layer_zero (R := R) h
  rw [Int.cast_zero] at hx₀ hy₀
  have h01 := h1 ((LieFiltration.ofEigenspaceAd R h).lie_mem (hF hx₀) hy₁)
  have h10 := h1 ((LieFiltration.ofEigenspaceAd R h).lie_mem hx₁ (hF hy₀))
  have h11 := h1 ((LieFiltration.ofEigenspaceAd R h).antitone (by norm_num)
    ((LieFiltration.ofEigenspaceAd R h).lie_mem hx₁ hy₁))
  have h00 := hβ.apply_lie_eq_zero x₀ y₀ (by simpa using hx₀) (by simpa using hy₀)
  simp only [add_lie, lie_add, map_add, h00, h01, h10, h11, add_zero]

end IsLeviCharacter

end TauCeti
