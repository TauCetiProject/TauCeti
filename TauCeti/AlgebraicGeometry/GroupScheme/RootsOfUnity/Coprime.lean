/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity
import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity.FiniteFlat
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.CategoryTheory.Monoidal.Mon

/-!
# Homomorphisms out of `μ_{NM}` for coprime `N` and `M`

For coprime `N` and `M`, the group scheme `μ_{NM}` is the product of its subgroup schemes `μ_N` and
`μ_M`. This file proves the resulting description of homomorphisms from `μ_{NM}` to a commutative
group scheme `G`: such a homomorphism is determined by its restrictions to `μ_N` and `μ_M`, and any
two homomorphisms on `μ_N` and `μ_M` are the restrictions of one on `μ_{NM}`. A homomorphism with
monomorphic restrictions is a monomorphism, whether or not `N` and `M` are coprime.

## Main results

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

variable {N M : ℕ} [NeZero N] [NeZero M] {G : Over S}

-- The group scheme `μ_L`, as a commutative group object.
private noncomputable abbrev muCommGrp (S : Scheme.{u}) (L : ℕ) [NeZero L] : CommGrp (Over S) :=
  ⟨(mu S L).X⟩

-- For `d ∣ L` the `d`-torsion of `μ_L` is `μ_d`.
private theorem exists_torsion_hom {L d : ℕ} [NeZero L] [NeZero d] (h : d ∣ L) :
    ∃ (a : (torsion (muCommGrp S L) d).X ⟶ (mu S d).X)
      (b : (mu S d).X ⟶ (torsion (muCommGrp S L) d).X), IsMonHom a ∧ b ≫ a = 𝟙 _ ∧
      a ≫ (muInclusion S h).hom.hom = torsionι (muCommGrp S L) d ∧
      b ≫ torsionι (muCommGrp S L) d = (muInclusion S h).hom.hom := by
  obtain ⟨a, ha⟩ := (exists_comp_muInclusion_iff h (torsionι (muCommGrp S L) d)).mpr
    (by simpa using torsionι_zpow (muCommGrp S L) d)
  obtain ⟨b, hb⟩ := (exists_comp_torsionι_iff (G := muCommGrp S L) (n := d)
    (muInclusion S h).hom.hom).mpr (by simp)
  have : IsMonHom (a ≫ (muInclusion S h).hom.hom) := ha ▸ isMonHom_torsionι _ _
  refine ⟨a, b, isMonHom_of_comp_mono a (muInclusion S h).hom.hom, ?_, ha, hb⟩
  rw [← cancel_mono (muInclusion S h).hom.hom, Category.assoc, ha, hb, Category.id_comp]

-- For coprime `N` and `M`, the inverse `p` of addition `μ_{NM}[N] × μ_{NM}[M] ⟶ μ_{NM}`.
private theorem exists_torsion_splitting (h : N.Coprime M) :
    ∃ p : (muCommGrp S (N * M)).X ⟶
        (torsion (muCommGrp S (N * M)) N).X ⊗ (torsion (muCommGrp S (N * M)) M).X,
      IsMonHom p ∧
      ((torsionι (muCommGrp S (N * M)) N ⊗ₘ torsionι (muCommGrp S (N * M)) M) ≫
        μ[(muCommGrp S (N * M)).X]) ≫ p = 𝟙 _ ∧
      p ≫ (torsionι (muCommGrp S (N * M)) N ⊗ₘ torsionι (muCommGrp S (N * M)) M) ≫
        μ[(muCommGrp S (N * M)).X] = 𝟙 _ := by
  have hG : 𝟙 (muCommGrp S (N * M)).X ^ (N * M : ℤ) = 1 := by
    rw [← Nat.cast_mul, zpow_natCast]
    exact mu_pow_eq_one _
  let e := torsionTensorIso (Nat.isCoprime_iff_coprime.mpr h) hG
  rw [← torsionTensorIso_hom_hom_hom (Nat.isCoprime_iff_coprime.mpr h) hG]
  -- composition of homomorphisms of group objects is by definition composition of the arrows
  exact ⟨e.inv.hom.hom, e.inv.hom.isMonHom_hom, congrArg (fun k ↦ k.hom.hom) e.hom_inv_id,
    congrArg (fun k ↦ k.hom.hom) e.inv_hom_id⟩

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
  obtain ⟨a, -, -, -, ha, -⟩ := exists_torsion_hom (S := S) (dvd_mul_right N M)
  obtain ⟨b, -, -, -, hb, -⟩ := exists_torsion_hom (S := S) (dvd_mul_left M N)
  obtain ⟨p, -, -, hp⟩ := exists_torsion_splitting (S := S) h
  rw [← Category.id_comp f, ← Category.id_comp g, ← hp]
  simp only [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, ← ha, ← hb, hN, hM]

/-- **A homomorphism out of `μ_{NM}` is a monomorphism if its restrictions to `μ_N` and `μ_M` are.**
Here `N` and `M` need not be coprime. -/
theorem mono_of_mono_muInclusion_comp (f : (mu S (N * M)).X ⟶ G) [IsMonHom f]
    [Mono ((muInclusion S (dvd_mul_right N M)).hom.hom ≫ f)]
    [Mono ((muInclusion S (dvd_mul_left M N)).hom.hom ≫ f)] : Mono f := by
  -- if a point `z` of `μ_{NM}` is in the kernel, then `z ^ N` is a point of `μ_M` in the kernel, so
  -- it is trivial and `z` is a point of `μ_N` in the kernel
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
  obtain ⟨a, a', _, haa', -, ha'⟩ := exists_torsion_hom (S := S) (dvd_mul_right N M)
  obtain ⟨b, b', _, hbb', -, hb'⟩ := exists_torsion_hom (S := S) (dvd_mul_left M N)
  obtain ⟨p, _, hp, -⟩ := exists_torsion_splitting (S := S) h
  -- `p` carries the sum of a point of each torsion subgroup to the pair of these points
  have hp {T : Over S} (x : T ⟶ (torsion (muCommGrp S (N * M)) N).X)
      (y : T ⟶ (torsion (muCommGrp S (N * M)) M).X) :
      ((x ≫ torsionι _ _) * (y ≫ torsionι _ _)) ≫ p = lift x y := by
    rw [← Category.comp_id (lift x y), ← hp, Category.assoc, lift_map_assoc, Hom.mul_def,
      Category.assoc]
  have hN := hp a' 1
  have hM := hp 1 b'
  rw [ha', MonObj.one_comp, _root_.mul_one] at hN
  rw [hb', MonObj.one_comp, _root_.one_mul] at hM
  refine ⟨p ≫ ((fst _ _ ≫ a ≫ f) * (snd _ _ ≫ b ≫ g)), inferInstance, ?_, ?_⟩
  · rw [reassoc_of% hN, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc, reassoc_of% haa',
      MonObj.one_comp, _root_.mul_one]
  · rw [reassoc_of% hM, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc, reassoc_of% hbb',
      MonObj.one_comp, _root_.one_mul]

end Hom

end TauCeti.GroupScheme
