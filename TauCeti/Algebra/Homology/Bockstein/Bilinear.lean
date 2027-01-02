/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Bockstein.Representatives
public import TauCeti.Algebra.Homology.ModuleCat.Bilinear

/-!
# The Bockstein rule for bilinear products

A product on cochains compatible with reduction modulo a regular scalar
induces a product on reduced cohomology. Taking the Bockstein obeys
the signed Leibniz rule for this product. This applies in particular
to cup products obtained from cosimplicial pairings.
-/

public section

open CategoryTheory HomologicalComplex

namespace TauCeti.CochainComplex

universe v

variable {R : Type*} [CommRing R] {r : R}
  {S₁ S₂ S₀ : ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ)}
  (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (h₀ : S₀.ShortExact)
  (u₁ : S₁.X₁ ⟶ S₁.X₂) (u₂ : S₂.X₁ ⟶ S₂.X₂) (u₀ : S₀.X₁ ⟶ S₀.X₂) [IsIso u₀]
  (hu₁ : ∀ i (x : S₁.X₁.X i), (S₁.f.f i).hom x = r • (u₁.f i).hom x)
  (hu₂ : ∀ i (x : S₂.X₁.X i), (S₂.f.f i).hom x = r • (u₂.f i).hom x)
  (hu₀ : ∀ i (x : S₀.X₁.X i), (S₀.f.f i).hom x = r • (u₀.f i).hom x)
  (μ : ∀ p q n : ℕ, p + q = n → S₁.X₂.X p →ₗ[R] S₂.X₂.X q →ₗ[R] S₀.X₂.X n)
  (hμ : ∀ (p q n : ℕ) (h : p + q = n) (a : S₁.X₂.X p) (b : S₂.X₂.X q),
    (S₀.X₂.d n (n + 1)).hom (μ p q n h a b) =
      μ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((S₁.X₂.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((S₂.X₂.d q (q + 1)).hom b))
  (ν : ∀ p q n : ℕ, p + q = n → S₁.X₃.X p →ₗ[R] S₂.X₃.X q →ₗ[R] S₀.X₃.X n)
  (hν : ∀ (p q n : ℕ) (h : p + q = n) (a : S₁.X₃.X p) (b : S₂.X₃.X q),
    (S₀.X₃.d n (n + 1)).hom (ν p q n h a b) =
      ν (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((S₁.X₃.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • ν p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((S₂.X₃.d q (q + 1)).hom b))

include hμ hu₁ hu₂ hu₀ in
/-- Signed product rule for the composite of the integral connecting map and reduction. -/
theorem bockstein_moduleCatHomologyMap₂
    (hg : ∀ (p q n : ℕ) (h : p + q = n) (a : S₁.X₂.X p) (b : S₂.X₂.X q),
      (S₀.g.f n).hom (μ p q n h a b) = ν p q n h ((S₁.g.f p).hom a) ((S₂.g.f q).hom b))
    (p q n : ℕ) (h : p + q = n) (x : S₁.X₃.homology p) (y : S₂.X₃.homology q) :
    (h₀.bockstein u₀ n (n + 1) rfl).hom (moduleCatHomologyMap₂ ν hν p q n h x y) =
      moduleCatHomologyMap₂ ν hν (p + 1) q (n + 1) (by omega)
          ((h₁.bockstein u₁ p (p + 1) rfl).hom x) y +
        (-1 : ℤ) ^ p • moduleCatHomologyMap₂ ν hν p (q + 1) (n + 1) (by omega) x
          ((h₂.bockstein u₂ q (q + 1) rfl).hom y) := by
  obtain ⟨a, da, z, dz, hda, ha, hza, rfl, hβa⟩ :=
    h₁.exists_bockstein_representatives u₁ hu₁ p (p + 1) rfl x
  obtain ⟨b, db, w, dw, hdb, hb, hzb, rfl, hβb⟩ :=
    h₂.exists_bockstein_representatives u₂ hu₂ q (q + 1) rfl y
  rw [hβa, hβb, moduleCatHomologyMap₂_homologyπ, moduleCatHomologyMap₂_homologyπ,
    moduleCatHomologyMap₂_homologyπ, ← map_zsmul, ← map_add]
  let d := μ (p + 1) q (n + 1) (by omega) da b +
    (-1 : ℤ) ^ p • μ p (q + 1) (n + 1) (by omega) a db
  refine h₀.bockstein_of_divided_coboundary u₀ hu₀ n (n + 1) rfl (μ p q n h a b) d _ _ ?_ ?_ ?_
  · unfold d
    rw [hμ, hda, hdb, map_smul, LinearMap.smul_apply, map_smul, smul_add,
      smul_comm ((-1 : ℤ) ^ p) r]
  · rw [hg, ha, hb, iCycles_moduleCatCyclesMap₂]
  · unfold d
    rw [map_add, map_zsmul, hg, hg, ha, hb, hza, hzb, map_add, map_zsmul,
      iCycles_moduleCatCyclesMap₂, iCycles_moduleCatCyclesMap₂]

end TauCeti.CochainComplex
