/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity
import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity.FiniteFlat
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Homomorphisms out of `μ_{NM}` for coprime `N` and `M`

For coprime `N` and `M`, the group scheme `μ_{NM}` is the product of its subgroup schemes `μ_N` and
`μ_M`. This file proves the resulting description of homomorphisms from `μ_{NM}` to a commutative
group scheme `G`: such a homomorphism is determined by its restrictions to `μ_N` and `μ_M`, and any
two homomorphisms on `μ_N` and `μ_M` are the restrictions of one on `μ_{NM}`. A homomorphism with
monomorphic restrictions is a monomorphism, whether or not `N` and `M` are coprime.

## Main results

* `TauCeti.GroupScheme.mono_muInclusion`: the inclusion `μ_d ⟶ μ_N` is a monomorphism.
* `TauCeti.GroupScheme.exists_comp_muInclusion_iff`: a point of `μ_N` lies in `μ_d` exactly when it
  is killed by `d`.
* `TauCeti.GroupScheme.mu_hom_pow_eq_one`: a homomorphism out of `μ_N` is killed by `N`.
* `TauCeti.GroupScheme.mu_hom_ext_of_coprime` and `TauCeti.GroupScheme.exists_muInclusion_comp_eq`:
  homomorphisms out of `μ_{NM}` for coprime `N` and `M`.
* `TauCeti.GroupScheme.mono_of_mono_muInclusion_comp`: a homomorphism out of `μ_{NM}` is a
  monomorphism if its restrictions to `μ_N` and `μ_M` are.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open scoped MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}}

/-- The inclusion `μ_d ⟶ μ_N` is a monomorphism of schemes over `S`: it is the base change of the
unit section of `μ_N` along the `d`-th power map. -/
instance mono_muInclusion {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) :
    Mono (muInclusion S h).hom.hom :=
  have : Mono η[(mu S N).X] := ⟨fun _ _ _ ↦ toUnit_unique _ _⟩
  MorphismProperty.of_isPullback (P := .monomorphisms _) (isPullback_muInclusion S h).flip this

/-- A point of `μ_N` with values in `T` lies in `μ_d` exactly when it is killed by `d`. -/
theorem exists_comp_muInclusion_iff {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) {T : Over S}
    (x : T ⟶ (mu S N).X) : (∃ y, y ≫ (muInclusion S h).hom.hom = x) ↔ x ^ d = 1 := by
  refine ⟨?_, fun hx ↦ ⟨(isPullback_muInclusion S h).lift x (toUnit _) ?_,
    (isPullback_muInclusion S h).lift_fst _ _ _⟩⟩
  · rintro ⟨y, rfl⟩
    exact mu_comp_pow_eq_one y _
  · rw [MonObj.comp_pow, Category.comp_id, hx, Hom.one_def]

/-- A homomorphism out of `μ_N` is killed by `N`. This is `mu_comp_pow_eq_one` at the universal
point of `μ_N`. -/
theorem mu_hom_pow_eq_one {N : ℕ} [NeZero N] {G : Over S} [MonObj G] (f : (mu S N).X ⟶ G)
    [IsMonHom f] : f ^ N = 1 := by
  simpa using mu_comp_pow_eq_one (𝟙 _) f

variable {N M : ℕ} [NeZero N] [NeZero M] {G : Over S}

-- For `L` with `N ∣ L`, `M ∣ L` and `L ∣ N * M`, and coprime `N` and `M`, the power of the identity
-- of `μ_L` with exponent `e ≡ 1` modulo `N` and `e ≡ 0` modulo `M` factors through a homomorphism
-- `p` to `μ_N`, which is the identity on `μ_N` and trivial on `μ_M`.
private theorem exists_projection_of_coprime {L : ℕ} [NeZero L] (hN : N ∣ L) (hM : M ∣ L)
    (hL : L ∣ N * M) (h : N.Coprime M) :
    ∃ (e : ℕ) (p : (mu S L).X ⟶ (mu S N).X), IsMonHom p ∧ e ≡ 1 [MOD N] ∧ e ≡ 0 [MOD M] ∧
      p ≫ (muInclusion S hN).hom.hom = 𝟙 _ ^ e ∧
      (muInclusion S hN).hom.hom ≫ p = 𝟙 _ ∧ (muInclusion S hM).hom.hom ≫ p = 1 := by
  obtain ⟨e, he, he'⟩ := Nat.chineseRemainder h 1 0
  obtain ⟨p, hp⟩ := (exists_comp_muInclusion_iff hN (𝟙 _ ^ e)).mpr <| by
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one]
    exact ((orderOf_dvd_of_pow_eq_one (mu_pow_eq_one _)).trans hL).trans
      (mul_comm e N ▸ mul_dvd_mul_left N (Nat.modEq_zero_iff_dvd.mp he'))
  have : IsMonHom (p ≫ (muInclusion S hN).hom.hom) := hp ▸ inferInstance
  -- the power of an inclusion of `μ_d` with exponent congruent to `b` modulo `d`
  have hpow {d : ℕ} [NeZero d] (hd : d ∣ L) {b : ℕ} (hb : e ≡ b [MOD d]) :
      (muInclusion S hd).hom.hom ≫ p ≫ (muInclusion S hN).hom.hom =
        (𝟙 _ ^ b) ≫ (muInclusion S hd).hom.hom := by
    rw [hp, MonObj.comp_pow, MonObj.pow_comp, Category.comp_id, Category.id_comp]
    exact pow_eq_pow_iff_modEq.mpr (hb.of_dvd (orderOf_dvd_of_pow_eq_one (mu_hom_pow_eq_one _)))
  refine ⟨e, p, isMonHom_of_comp_mono p (muInclusion S hN).hom.hom, he, he', hp, ?_, ?_⟩
  · rw [← cancel_mono (muInclusion S hN).hom.hom, Category.assoc, hpow hN he, pow_one]
  · rw [← cancel_mono (muInclusion S hN).hom.hom, Category.assoc, hpow hM he', pow_zero,
      MonObj.one_comp, MonObj.one_comp]

-- For coprime `N` and `M`, homomorphisms `p` and `q` which exhibit `μ_{NM}` as the product of `μ_N`
-- and `μ_M`.
private theorem exists_projections_of_coprime (h : N.Coprime M) :
    ∃ (p : (mu S (N * M)).X ⟶ (mu S N).X) (q : (mu S (N * M)).X ⟶ (mu S M).X),
      IsMonHom p ∧ IsMonHom q ∧
      (p ≫ (muInclusion S (dvd_mul_right N M)).hom.hom) *
        (q ≫ (muInclusion S (dvd_mul_left M N)).hom.hom) = 𝟙 _ ∧
      ((muInclusion S (dvd_mul_right N M)).hom.hom ≫ p = 𝟙 _ ∧
        (muInclusion S (dvd_mul_right N M)).hom.hom ≫ q = 1) ∧
      (muInclusion S (dvd_mul_left M N)).hom.hom ≫ p = 1 ∧
      (muInclusion S (dvd_mul_left M N)).hom.hom ≫ q = 𝟙 _ := by
  obtain ⟨e, p, hp, he, he', hpe, hNp, hMp⟩ := exists_projection_of_coprime (S := S)
    (dvd_mul_right N M) (dvd_mul_left M N) dvd_rfl h
  obtain ⟨k, q, hq, hk', hk, hqk, hMq, hNq⟩ := exists_projection_of_coprime (S := S)
    (dvd_mul_left M N) (dvd_mul_right N M) (mul_comm N M).dvd h.symm
  refine ⟨p, q, hp, hq, ?_, ⟨hNp, hNq⟩, hMp, hMq⟩
  have hek : e + k ≡ 1 [MOD N * M] :=
    (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨he.add hk, he'.add hk'⟩
  rw [hpe, hqk, ← pow_add, pow_eq_pow_iff_modEq.mpr (hek.of_dvd (orderOf_dvd_of_pow_eq_one
    (mu_pow_eq_one _))), pow_one]

section Hom

variable [MonObj G]

/-- **A homomorphism out of `μ_{NM}` is determined by its restrictions to `μ_N` and `μ_M`**, for
coprime `N` and `M`. -/
theorem mu_hom_ext_of_coprime (h : N.Coprime M) {f g : (mu S (N * M)).X ⟶ G} [IsMonHom f]
    [IsMonHom g]
    (hN : (muInclusion S (dvd_mul_right N M)).hom.hom ≫ f =
      (muInclusion S (dvd_mul_right N M)).hom.hom ≫ g)
    (hM : (muInclusion S (dvd_mul_left M N)).hom.hom ≫ f =
      (muInclusion S (dvd_mul_left M N)).hom.hom ≫ g) : f = g := by
  obtain ⟨p, q, -, -, h1, -⟩ := exists_projections_of_coprime (S := S) h
  rw [← Category.id_comp f, ← Category.id_comp g, ← h1, MonObj.mul_comp, MonObj.mul_comp]
  simp only [Category.assoc, hN, hM]

/-- **A homomorphism out of `μ_{NM}` is a monomorphism if its restrictions to `μ_N` and `μ_M` are.**
Here `N` and `M` need not be coprime: if a point `z` of `μ_{NM}` is in the kernel, then `z ^ N` is a
point of `μ_M` in the kernel, so `z` is a point of `μ_N`. -/
theorem mono_of_mono_muInclusion_comp (f : (mu S (N * M)).X ⟶ G) [IsMonHom f]
    [Mono ((muInclusion S (dvd_mul_right N M)).hom.hom ≫ f)]
    [Mono ((muInclusion S (dvd_mul_left M N)).hom.hom ≫ f)] : Mono f := by
  refine ⟨fun {T} x y hxy ↦ ?_⟩
  have key {d : ℕ} [NeZero d] (hd : d ∣ N * M) [Mono ((muInclusion S hd).hom.hom ≫ f)]
      {z : T ⟶ (mu S (N * M)).X} (hz : z ^ d = 1) (hzf : z ≫ f = 1) : z = 1 := by
    obtain ⟨w, rfl⟩ := (exists_comp_muInclusion_iff hd z).mpr hz
    have hw : w = 1 := by
      rw [← cancel_mono ((muInclusion S hd).hom.hom ≫ f), ← Category.assoc, hzf, MonObj.one_comp]
    rw [hw, MonObj.one_comp]
  have hz : (x * y⁻¹) ≫ f = 1 := by
    rw [MonObj.mul_comp, hxy, ← MonObj.mul_comp, mul_inv_cancel, MonObj.one_comp]
  exact mul_inv_eq_one.mp <| key (dvd_mul_right N M) (key (dvd_mul_left M N)
    (by rw [← pow_mul, mu_pow_eq_one]) (by rw [MonObj.pow_comp, hz, one_pow])) hz

/-- **Homomorphisms on `μ_N` and `μ_M` extend to `μ_{NM}`**: for coprime `N` and `M`, homomorphisms
`f` and `g` from `μ_N` and `μ_M` to a commutative group scheme are the restrictions of a
homomorphism on `μ_{NM}`, which is unique by `mu_hom_ext_of_coprime`. -/
theorem exists_muInclusion_comp_eq [IsCommMonObj G] (h : N.Coprime M) (f : (mu S N).X ⟶ G)
    (g : (mu S M).X ⟶ G) [IsMonHom f] [IsMonHom g] :
    ∃ k : (mu S (N * M)).X ⟶ G, IsMonHom k ∧
      (muInclusion S (dvd_mul_right N M)).hom.hom ≫ k = f ∧
      (muInclusion S (dvd_mul_left M N)).hom.hom ≫ k = g := by
  obtain ⟨p, q, _, _, -, ⟨hNp, hNq⟩, hMp, hMq⟩ :=
    exists_projections_of_coprime (S := S) h
  refine ⟨(p ≫ f) * (q ≫ g), inferInstance, ?_, ?_⟩
  · rw [MonObj.comp_mul, reassoc_of% hNp, reassoc_of% hNq, MonObj.one_comp, _root_.mul_one]
  · rw [MonObj.comp_mul, reassoc_of% hMp, reassoc_of% hMq, MonObj.one_comp, _root_.one_mul]

end Hom

end TauCeti.GroupScheme
