/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Exponent
public import TauCeti.AlgebraicGeometry.AbelianVariety.GaloisCohomology.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TateShafarevich

/-!
# The Tate–Shafarevich group of an abelian variety and push-forward along homomorphisms

For an abelian variety `A` over a number field `K`, the Tate–Shafarevich group `Sha(A/K)` is the
group of classes of `H¹(G_K, A(Kᵃˡᵍ))` whose restriction to the completion `K_v` vanishes for every
place `v` of `K`, finite and infinite. It is Mathlib's `ContinuousCohomology.tateShafarevich` in
degree one for the discrete Galois module `AbelianVariety.galoisModule A`, over the completions
`TauCeti.GlobalNumberFields.Place.Completion`.

A homomorphism `f : A ⟶ B` of abelian varieties induces a push-forward `f_* : Sha(A/K) → Sha(B/K)`,
through its action on geometric points. The push-forward is functorial, additive in `f`, and
multiplication by `n` on `A` induces multiplication by `n` on `Sha(A/K)`. Consequently, if
`ψ ∘ φ = [n]` then the kernel of `φ_*` is killed by `n`, so periods can be bounded along `φ`: if
`e` kills `Sha(B/K)` then `n * e` kills `Sha(A/K)`. Every isogeny `φ` has such a `ψ`, with `n` its
degree, so if `Sha(B/K)` has finite exponent and `φ : A ⟶ B` is an isogeny, then `Sha(A/K)` has
finite exponent.

## Main definitions

* `AbelianVariety.sha A`: the Tate–Shafarevich group `Sha(A/K)`.
* `AbelianVariety.shaMap f`: the push-forward `f_* : Sha(A/K) → Sha(B/K)`.

## Main results

* `AbelianVariety.mem_sha_iff`: membership in `Sha(A/K)` is local triviality at every place.
* `AbelianVariety.shaMap_id`, `AbelianVariety.shaMap_comp`, `AbelianVariety.shaMap_mul`,
  `AbelianVariety.shaMap_one`, `AbelianVariety.shaMap_mulBy`: functoriality and additivity.
* `AbelianVariety.ker_shaMap_le_torsionBy`: if `φ ≫ ψ = [n]`, the kernel of `φ_*` is killed by
  `n`; `AbelianVariety.ker_shaMap_le_torsionBy_deg`: it is killed by the degree of `φ`.
* `AbelianVariety.nsmul_sha_eq_zero_of_comp_eq_mulBy` and
  `AbelianVariety.IsIsogeny.exponentExists_sha`: bounds on the exponent of `Sha(B/K)` give bounds
  on that of `Sha(A/K)`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, second edition (2006), Chapter I, §6.
* J. S. Milne, *Abelian Varieties*, version 2.0 (2008), Chapter I, Remark 8.6.
-/

public section

open CategoryTheory ContinuousCohomology

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] [NumberField K] {A B C : AbelianVariety K}

/-- The Tate–Shafarevich group `Sha(A/K)` of an abelian variety over a number field: the classes of
`H¹(G_K, A(Kᵃˡᵍ))` whose restriction to the completion at every place, finite and infinite,
vanishes. -/
noncomputable def sha (A : AbelianVariety K) :
    AddSubgroup
      (continuousCohomology (k := ℤ) (G := Field.absoluteGaloisGroup K) 1 (galoisModule A)) :=
  tateShafarevich (K := K) (GlobalNumberFields.Place.Completion (K := K)) (galoisModule A) 1

/-- `Sha(A/K)` is Mathlib's Tate–Shafarevich group of the Galois module `A(Kᵃˡᵍ)` in degree one,
over the completions of `K`. -/
theorem sha_def (A : AbelianVariety K) :
    sha A =
      tateShafarevich (K := K) (GlobalNumberFields.Place.Completion (K := K)) (galoisModule A) 1 :=
  (rfl)

/-- A class of `H¹(G_K, A(Kᵃˡᵍ))` lies in `Sha(A/K)` exactly when its restriction to the completion
at every place vanishes. -/
theorem mem_sha_iff
    {x : continuousCohomology (k := ℤ) (G := Field.absoluteGaloisGroup K) 1 (galoisModule A)} :
    x ∈ sha A ↔ ∀ v : GlobalNumberFields.Place K,
      (resMap (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) (𝟙 _) 1).hom x = 0 :=
  mem_tateShafarevich _ _ _ x

/-- The push-forward `f_* : Sha(A/K) → Sha(B/K)` along a homomorphism `f : A ⟶ B`, induced by the
action of `f` on geometric points. -/
noncomputable def shaMap (f : A ⟶ B) : sha A →+ sha B :=
  TauCeti.ContinuousCohomology.tateShafarevichMap _ 1 (galoisModuleMap f)

/-- The push-forward on `Sha` is the map on `H¹` induced by the action on geometric points. -/
@[simp]
theorem coe_shaMap_apply (f : A ⟶ B) (x : sha A) :
    (shaMap f x :
        continuousCohomology (k := ℤ) (G := Field.absoluteGaloisGroup K) 1 (galoisModule B)) =
      ((continuousCohomologyFunctor ℤ (Field.absoluteGaloisGroup K) 1).map (galoisModuleMap f)).hom
        (x : continuousCohomology (k := ℤ) (G := Field.absoluteGaloisGroup K) 1 (galoisModule A)) :=
  TauCeti.ContinuousCohomology.coe_tateShafarevichMap_apply _ _ _ x

/-- The identity homomorphism induces the identity of `Sha(A/K)`. -/
@[simp]
theorem shaMap_id : shaMap (𝟙 A) = AddMonoidHom.id (sha A) := by
  rw [shaMap, galoisModuleMap_id, TauCeti.ContinuousCohomology.tateShafarevichMap_id]
  -- The two identities differ only in writing `sha A` for its defining Tate–Shafarevich group.
  rfl

/-- The push-forward on `Sha` is functorial. -/
@[simp]
theorem shaMap_comp (f : A ⟶ B) (g : B ⟶ C) : shaMap (f ≫ g) = (shaMap g).comp (shaMap f) := by
  rw [shaMap, galoisModuleMap_comp, TauCeti.ContinuousCohomology.tateShafarevichMap_comp]
  -- The two composites differ only in writing `sha` for its defining Tate–Shafarevich groups and
  -- `shaMap` for the map of Tate–Shafarevich groups it abbreviates.
  rfl

open scoped Hom in
/-- The pointwise product of homomorphisms induces the sum of the push-forwards. -/
@[simp]
theorem shaMap_mul (f g : A ⟶ B) : shaMap (f * g) = shaMap f + shaMap g := by
  rw [shaMap, galoisModuleMap_mul, TauCeti.ContinuousCohomology.tateShafarevichMap_add]
  -- The two sums differ only in writing `sha` for its defining Tate–Shafarevich groups and
  -- `shaMap` for the map of Tate–Shafarevich groups it abbreviates.
  rfl

open scoped Hom in
/-- The identity element of the group of homomorphisms induces the zero map on `Sha`. -/
@[simp]
theorem shaMap_one : shaMap (1 : A ⟶ B) = 0 := by
  rw [shaMap, galoisModuleMap_one, TauCeti.ContinuousCohomology.tateShafarevichMap_zero]
  -- The two zeros differ only in writing `sha A` for its defining Tate–Shafarevich group.
  rfl

open scoped Hom in
/-- An integer power of a homomorphism, for the pointwise group law, induces the corresponding
multiple of its push-forward. -/
@[simp]
theorem shaMap_zpow (f : A ⟶ B) (n : ℤ) : shaMap (f ^ n) = n • shaMap f := by
  simpa only [AddMonoidHom.mk'_apply, toMul_zsmul, toMul_ofMul] using
    map_zsmul (AddMonoidHom.mk' (fun g : Additive (A ⟶ B) ↦ shaMap g.toMul)
      fun g h ↦ shaMap_mul g.toMul h.toMul) n (Additive.ofMul f)

open scoped Hom in
/-- The pointwise inverse of a homomorphism induces the negated push-forward. -/
@[simp]
theorem shaMap_inv (f : A ⟶ B) : shaMap f⁻¹ = -shaMap f := by
  rw [← zpow_neg_one, shaMap_zpow, neg_one_zsmul]

/-- Multiplication by `n` on `A` induces multiplication by `n` on `Sha(A/K)`. -/
@[simp]
theorem shaMap_mulBy (n : ℤ) : shaMap (mulBy A n) = n • AddMonoidHom.id (sha A) := by
  rw [shaMap, galoisModuleMap_mulBy, TauCeti.ContinuousCohomology.tateShafarevichMap_zsmul,
    TauCeti.ContinuousCohomology.tateShafarevichMap_id]
  -- The two sides differ only in writing `sha A` for its defining Tate–Shafarevich group.
  rfl

/-- If `φ ≫ ψ = [n]`, that is `ψ ∘ φ = [n]`, then `n` kills every class of `Sha(A/K)` that `φ_*`
sends to zero. -/
theorem zsmul_eq_zero_of_shaMap_eq_zero {φ : A ⟶ B} {ψ : B ⟶ A} {n : ℤ}
    (h : φ ≫ ψ = mulBy A n) {x : sha A} (hx : shaMap φ x = 0) : n • x = 0 := by
  have := congrArg (fun F : sha A →+ sha A ↦ F x) (shaMap_comp φ ψ)
  simp only [h, shaMap_mulBy, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
    AddMonoidHom.coe_comp, Function.comp_apply, hx, _root_.map_zero] at this
  exact this

/-- If `φ ≫ ψ = [n]`, the kernel of the push-forward `φ_* : Sha(A/K) → Sha(B/K)` lies in the
`n`-torsion of `Sha(A/K)`. -/
theorem ker_shaMap_le_torsionBy {φ : A ⟶ B} {ψ : B ⟶ A} {n : ℤ} (h : φ ≫ ψ = mulBy A n) :
    (shaMap φ).ker ≤ AddSubgroup.torsionBy (sha A) n := fun _ hx ↦
  (Submodule.mem_torsionBy_iff _ _).mpr (zsmul_eq_zero_of_shaMap_eq_zero h hx)

/-- If `φ ≫ ψ = [n]` and `e` kills `Sha(B/K)`, then `n * e` kills `Sha(A/K)`. -/
theorem nsmul_sha_eq_zero_of_comp_eq_mulBy {φ : A ⟶ B} {ψ : B ⟶ A} {n : ℕ}
    (h : φ ≫ ψ = mulBy A n) {e : ℕ} (he : ∀ y : sha B, e • y = 0) (x : sha A) :
    (n * e) • x = 0 := by
  have hx : shaMap φ (e • x) = 0 := by rw [map_nsmul, he]
  rw [mul_nsmul', ← natCast_zsmul, zsmul_eq_zero_of_shaMap_eq_zero h hx]

/-- If `φ ≫ ψ = [n]` for some `n ≠ 0` and `Sha(B/K)` has finite exponent, so does `Sha(A/K)`. -/
theorem exponentExists_sha_of_comp_eq_mulBy {φ : A ⟶ B} {ψ : B ⟶ A} {n : ℕ} (hn : n ≠ 0)
    (h : φ ≫ ψ = mulBy A n) (hB : AddMonoid.ExponentExists (sha B)) :
    AddMonoid.ExponentExists (sha A) := by
  obtain ⟨e, he, hBe⟩ := hB
  exact ⟨n * e, Nat.mul_pos (Nat.pos_of_ne_zero hn) he,
    nsmul_sha_eq_zero_of_comp_eq_mulBy h hBe⟩

/-- The kernel of the push-forward `φ_* : Sha(A/K) → Sha(B/K)` is killed by the degree of `φ`. For
an isogeny this is the quasi-inverse `ψ` with `φ ≫ ψ = [deg φ]`; any other homomorphism has degree
zero, and the statement is empty. -/
theorem ker_shaMap_le_torsionBy_deg (φ : A ⟶ B) :
    (shaMap φ).ker ≤ AddSubgroup.torsionBy (sha A) (deg φ) := by
  by_cases hφ : IsIsogeny φ
  · obtain ⟨ψ, h, -⟩ := hφ.exists_comp_eq_mulBy_deg
    exact ker_shaMap_le_torsionBy h
  · rw [(deg_eq_zero_iff φ).mpr hφ]
    exact fun x _ ↦ (Submodule.mem_torsionBy_iff _ _).mpr (zero_smul ℤ x)

/-- If `φ : A ⟶ B` is an isogeny and `Sha(B/K)` has finite exponent, so does `Sha(A/K)`. -/
theorem IsIsogeny.exponentExists_sha {φ : A ⟶ B} (hφ : IsIsogeny φ)
    (hB : AddMonoid.ExponentExists (sha B)) : AddMonoid.ExponentExists (sha A) := by
  obtain ⟨ψ, h, -⟩ := hφ.exists_comp_eq_mulBy_deg
  exact exponentExists_sha_of_comp_eq_mulBy (deg_pos hφ).ne' h hB

end TauCeti.AlgebraicGeometry.AbelianVariety
