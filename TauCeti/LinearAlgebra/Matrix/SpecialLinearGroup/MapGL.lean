/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import Mathlib.Algebra.CharP.Algebra
import TauCeti.GroupTheory.IsPerfect
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Base change of special linear matrices into the general linear group

For an `R`-algebra `S`, the image in `GL(n, S)` of `g ∈ SL(n, R)` is also the image of its base
change `map (algebraMap R S) g ∈ SL(n, S)` (`Matrix.SpecialLinearGroup.mapGL_map_algebraMap`), and
the base change of `g` read in `GL(n, R)` (`Matrix.SpecialLinearGroup.mapGL_eq_map_toGL`).

Let `ρ : G →* GL(n, k)` be a homomorphism, `f : k →+* S` a change of coefficients and
`Q ∈ GL(n, S)`. We compare the image of `ρ`, after `f` and conjugation by `Q`, with that of
`SL(n, R)` in `GL(n, S)`. For instance, `ρ` may be a residual Galois representation whose image is
conjugate to `SL(2, 𝔽_p)` over an algebraic closure of `k`.

* `Matrix.SpecialLinearGroup.exists_innerAut_map_eq_of_range_mapGL_le`: if the conjugated image
  contains that of `SL(n, R)`, every matrix of `SL(n, R)` is of the form `Q f(ρ g) Q⁻¹` over `S`.
  For `n = 2` this applies to `[[1, 1], [0, 1]]` and its transpose
  (`Matrix.SpecialLinearGroup.exists_innerAut_map_eq_unipotent_of_range_mapGL_le`).
* `TauCeti.natCard_range_eq_of_range_eq_range_mapGL`: if the two images are equal and
  `R → S` and `f` are injective, the image of `ρ` has the order of `SL(n, R)`.
* `TauCeti.exists_mem_ker_apply_eq_of_range_eq_range_mapGL`: if the two images are equal, `f` is
  injective and `SL(n, R)` is perfect, the kernel of every homomorphism from `G` to a commutative
  monoid meets every fibre of `ρ`.
* `TauCeti.exists_charpoly_apply_eq_of_range_mapGL_le`: if the image of `ρ` contains a conjugate of
  `SL(2, 𝔽_p)` with `p ≥ 5`, some `ρ g` has the two distinct eigenvalues `2` and `1 / 2` in `k`.
-/

public section

namespace Matrix.SpecialLinearGroup

/-- The scalar extension of a special linear matrix over the same ring is its general linear
image. -/
theorem mapGL_self_eq_toGL {n A : Type*} [Fintype n] [DecidableEq n]
    [CommRing A] (g : SpecialLinearGroup n A) :
    Matrix.SpecialLinearGroup.mapGL A g = Matrix.SpecialLinearGroup.toGL g := by
  ext i j
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Algebra R S]

/-- The base change of `g ∈ SL(n, R)` to `SL(n, S)` has the image of `g` in `GL(n, S)`. -/
theorem mapGL_map_algebraMap (g : SpecialLinearGroup n R) :
    mapGL S (map (algebraMap R S) g) = mapGL S g := by
  ext i j
  simp [mapGL_coe_matrix]

/-- The image of `g ∈ SL(n, R)` in `GL(n, S)` is the base change of `g` read in `GL(n, R)`. -/
theorem mapGL_eq_map_toGL (g : SpecialLinearGroup n R) :
    mapGL S g = GeneralLinearGroup.map (algebraMap R S) g.toGL := by
  ext i j
  simp [mapGL_coe_matrix]

/-- If the image of `ρ`, after `f` and conjugation by `Q`, contains that of `SL(n, R)`, then every
matrix of `SL(n, R)` is of the form `Q f(ρ g) Q⁻¹` over `S`. -/
theorem exists_innerAut_map_eq_of_range_mapGL_le {k G : Type*} [CommRing k] [Group G]
    {ρ : G →* GL n k} {f : k →+* S} {Q : GL n S}
    (hρ : (mapGL S : SpecialLinearGroup n R →* GL n S).range ≤
      ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range)
    (s : SpecialLinearGroup n R) :
    ∃ g, GeneralLinearGroup.innerAut Q ((ρ g : Matrix n n k).map f) =
      (s : Matrix n n R).map (algebraMap R S) := by
  obtain ⟨g, hg⟩ := hρ ⟨s, rfl⟩
  exact ⟨g, (GeneralLinearGroup.coe_conj_comp_map_comp_apply ρ f Q g).symm.trans
    ((congrArg Units.val hg).trans (mapGL_coe_matrix s))⟩

/-- If the image of `ρ`, after `f` and conjugation by `Q`, contains that of `SL(2, R)`, then
`[[1, 1], [0, 1]]` and its transpose `[[1, 0], [1, 1]]` are of the form `Q f(ρ g) Q⁻¹` over `S`. -/
theorem exists_innerAut_map_eq_unipotent_of_range_mapGL_le {k G : Type*} [CommRing k] [Group G]
    {ρ : G →* GL (Fin 2) k} {f : k →+* S} {Q : GL (Fin 2) S}
    (hρ : (mapGL S : SpecialLinearGroup (Fin 2) R →* GL (Fin 2) S).range ≤
      ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range) :
    (∃ u, GeneralLinearGroup.innerAut Q ((ρ u : Matrix (Fin 2) (Fin 2) k).map f) =
      !![1, 1; 0, 1]) ∧
    ∃ v, GeneralLinearGroup.innerAut Q ((ρ v : Matrix (Fin 2) (Fin 2) k).map f) =
      !![1, 0; 1, 1] := by
  obtain ⟨u, hu⟩ := exists_innerAut_map_eq_of_range_mapGL_le hρ ⟨!![1, 1; 0, 1], by simp⟩
  obtain ⟨v, hv⟩ := exists_innerAut_map_eq_of_range_mapGL_le hρ ⟨!![1, 0; 1, 1], by simp⟩
  exact ⟨⟨u, hu.trans (by simp [← Matrix.ext_iff])⟩, v, hv.trans (by simp [← Matrix.ext_iff])⟩

end Matrix.SpecialLinearGroup

namespace TauCeti

open Matrix SpecialLinearGroup

/-- **An image conjugate to `SL(n, R)` has its order.** If `R → S` and `f : k →+* S` are injective
and the image of `ρ`, after `f` and conjugation by `Q`, is that of `SL(n, R)`, then the image of
`ρ` has `|SL(n, R)|` elements. -/
theorem natCard_range_eq_of_range_eq_range_mapGL {n R S k G : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] [Algebra R S] [FaithfulSMul R S] [CommRing k] [Group G]
    {ρ : G →* GL n k} {f : k →+* S} {Q : GL n S} (hf : Function.Injective f)
    (hρ : ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range =
      (mapGL S : SpecialLinearGroup n R →* GL n S).range) :
    Nat.card ρ.range = Nat.card (SpecialLinearGroup n R) := by
  have hφ : Function.Injective ((MulAut.conj Q).toMonoidHom.comp (GeneralLinearGroup.map f)) :=
    (MulAut.conj Q).injective.comp (GeneralLinearGroup.map_injective hf)
  rw [← Subgroup.card_map_of_injective hφ, ← MonoidHom.range_comp, MonoidHom.comp_assoc, hρ,
    ← Nat.card_congr (MonoidHom.ofInjective mapGL_injective).toEquiv]

/-- **An abelian character is trivial somewhere on every fibre of an image conjugate to a perfect
`SL(n, R)`.** If `f` is injective, the image of `ρ`, after `f` and conjugation by `Q`, is that of
`SL(n, R)`, and `SL(n, R)` is perfect, then for every homomorphism `χ` from `G` to a commutative
monoid and every `g` there is `σ` with `χ σ = 1` and `ρ σ = ρ g`. For instance `SL(2, 𝔽_p)` is
perfect for `p ≥ 5`. -/
theorem exists_mem_ker_apply_eq_of_range_eq_range_mapGL {n R S k G C : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] [CommRing S] [Algebra R S] [CommRing k] [Group G] [CommMonoid C]
    [Group.IsPerfect (SpecialLinearGroup n R)] {ρ : G →* GL n k}
    {f : k →+* S} {Q : GL n S} (hf : Function.Injective f)
    (hρ : ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range =
      (mapGL S : SpecialLinearGroup n R →* GL n S).range) (χ : G →* C) (g : G) :
    ∃ σ ∈ χ.ker, ρ σ = ρ g := by
  set π := (MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)
  have : Group.IsPerfect π.range := hρ ▸ Group.IsPerfect.range _
  obtain ⟨σ, hσ, hσg⟩ := (π.map_ker_eq_range_of_isPerfect χ).ge ⟨g, rfl⟩
  exact ⟨σ, hσ, GeneralLinearGroup.map_injective hf ((MulAut.conj Q).injective hσg)⟩

open Polynomial in
/-- **An image containing a conjugate of `SL(2, 𝔽_p)` has an element with eigenvalues `2` and
`1 / 2`.** If `p ≥ 5`, `f : k →+* K` is a homomorphism from a field to a nontrivial commutative
`𝔽_p`-algebra and the image of `ρ`, after `f` and conjugation by `Q`, contains that of
`SL(2, 𝔽_p)`, then some `ρ g` has characteristic polynomial `(X - 2) (X - 2⁻¹)`, and `2⁻¹ ≠ 2` in
`k`. -/
theorem exists_charpoly_apply_eq_of_range_mapGL_le {k K G : Type*} [Field k] [CommRing K]
    [Nontrivial K] [Group G] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] (hp : 5 ≤ p)
    {ρ : G →* GL (Fin 2) k} (f : k →+* K) (Q : GL (Fin 2) K)
    (hρ : (mapGL K : SpecialLinearGroup (Fin 2) (ZMod p) →* GL (Fin 2) K).range ≤
      ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range) :
    (2⁻¹ : k) ≠ 2 ∧
      ∃ g, (ρ g : Matrix (Fin 2) (Fin 2) k).charpoly = (X - C 2) * (X - C 2⁻¹) := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have : CharP k p := (f.charP_iff f.injective p).2 inferInstance
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime (ZMod p) Nat.prime_two (by omega : p ≠ 2)
  have h2k : (2 : k) ≠ 0 := by
    exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_two (by omega : p ≠ 2)
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- `2⁻¹ = 2` would give `3 = 0` in `k`.
    have h4 := mul_inv_cancel₀ h2k
    rw [h] at h4
    exact CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_three (by omega : p ≠ 3)
      (by push_cast; linear_combination h4)
  -- The inverses of `2` in `k` and in `𝔽_p` have the same image in `K`.
  have hinv : algebraMap (ZMod p) K 2⁻¹ = f 2⁻¹ :=
    left_inv_eq_right_inv (a := 2)
      (by rw [← map_ofNat (algebraMap (ZMod p) K), ← map_mul, inv_mul_cancel₀ h2, map_one])
      (by rw [← map_ofNat f, ← map_mul, mul_inv_cancel₀ h2k, map_one])
  obtain ⟨g, hg⟩ := exists_innerAut_map_eq_of_range_mapGL_le hρ
    ⟨!![2, 0; 0, 2⁻¹], by simp [Matrix.det_fin_two, h2]⟩
  have hdiag : (Matrix.diagonal ![2, 2⁻¹] : Matrix (Fin 2) (Fin 2) k).map f =
      Q * (ρ g : Matrix (Fin 2) (Fin 2) k).map f * (Q⁻¹ : GL (Fin 2) K) := by
    rw [← GeneralLinearGroup.innerAut_apply, hg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [map_ofNat, ← hinv]
  refine ⟨g, ?_⟩
  rw [← Matrix.charpoly_eq_of_map_eq_conj f.injective hdiag, Matrix.charpoly_diagonal]
  simp [Fin.prod_univ_two]

end TauCeti
