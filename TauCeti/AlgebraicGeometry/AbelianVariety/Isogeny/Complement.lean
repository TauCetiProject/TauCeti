/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Criteria
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse

/-!
# Complements of abelian subvarieties and retractions up to isogeny

Let `i : B ⟶ A` be a homomorphism of abelian varieties over an arbitrary field. This file proves
that `i` has a complement up to isogeny, that is an abelian subvariety `j : C ⟶ A` such that
`B × C ⟶ A`, `(b, c) ↦ i b + j c`, is an isogeny, if and only if `i` has a retraction up to isogeny,
that is a homomorphism `r : A ⟶ B` with `r ∘ i = [n]` for some `n ≠ 0`
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isClosedImmersion_isIsogeny_prod_iff`).

Given `r`, the complement is the image of the endomorphism `[n] - i ∘ r` of `A`. So over an
arbitrary field Poincaré's reducibility theorem for an abelian subvariety `i : B ⟶ A` is the
existence of the homomorphism `r`, which is proved in
`TauCeti.AlgebraicGeometry.AbelianVariety.PoincareReducibility`. The group law on homomorphisms is
written multiplicatively.

The file also describes the points of the addition map `B × C ⟶ A` of any two homomorphisms
`i : B ⟶ A` and `j : C ⟶ A`
(`TauCeti.AlgebraicGeometry.AbelianVariety.comp_toOverHom_fst_comp_mul_snd_comp`) and of its kernel.
If `i` is a monomorphism, then the kernel embeds in `C`, and if `j` is one, then it embeds in `B`
(`TauCeti.AlgebraicGeometry.AbelianVariety.mono_kernel_ι_comp_snd`,
`TauCeti.AlgebraicGeometry.AbelianVariety.mono_kernel_ι_comp_fst`).

## References

* D. Mumford, *Abelian Varieties*, §19, Theorem 1 and its corollaries.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-! ### The addition map and its kernel -/

section Sum

open Limits CartesianMonoidalCategory MonObj

variable {C : AbelianVariety K} (i : B ⟶ A) (j : C ⟶ A)

/-- The addition map `B × C ⟶ A`, `(b, c) ↦ i b + j c`, on points. -/
theorem comp_toOverHom_fst_comp_mul_snd_comp {T : Over (Spec (.of K))}
    (x : T ⟶ (prod B C).toOver) :
    x ≫ Hom.toOverHom ((prod.fst B C ≫ i) * (prod.snd B C ≫ j)) =
      ((x ≫ Hom.toOverHom (prod.fst B C)) ≫ Hom.toOverHom i) *
        ((x ≫ Hom.toOverHom (prod.snd B C)) ≫ Hom.toOverHom j) := by
  simp only [Hom.toOverHom_mul, Hom.toOverHom_comp, MonObj.comp_mul, Category.assoc]

/-- A point of the kernel of the addition map `B × C ⟶ A`, `(b, c) ↦ i b + j c`, has components `b`
and `c` with `i b + j c = 0`. -/
theorem comp_kernel_ι_fst_comp_mul_snd_comp_eq_one {T : Over (Spec (.of K))}
    (x : T ⟶ (kernel ((prod.fst B C ≫ i) * (prod.snd B C ≫ j)).hom.hom).X) :
    (((x ≫ (kernel.ι ((prod.fst B C ≫ i) * (prod.snd B C ≫ j)).hom.hom).hom.hom) ≫
        Hom.toOverHom (prod.fst B C)) ≫ Hom.toOverHom i) *
      (((x ≫ (kernel.ι ((prod.fst B C ≫ i) * (prod.snd B C ≫ j)).hom.hom).hom.hom) ≫
        Hom.toOverHom (prod.snd B C)) ≫ Hom.toOverHom j) = 1 := by
  rw [← comp_toOverHom_fst_comp_mul_snd_comp, toOverHom_eq_forget₂Grp_map,
    CommGrp.forget₂Grp_map_hom, Category.assoc, GroupScheme.kernel_ι_comp_hom, MonObj.comp_one]

/-- If `j : C ⟶ A` is a monomorphism, then the first projection embeds the kernel of the addition
map `B × C ⟶ A`, `(b, c) ↦ i b + j c`, in `B`. -/
theorem mono_kernel_ι_comp_fst [Mono (Hom.toOverHom j)] :
    Mono ((kernel.ι ((prod.fst B C ≫ i) * (prod.snd B C ≫ j)).hom.hom).hom.hom ≫
      Hom.toOverHom (prod.fst B C)) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  rw [← Category.assoc, ← Category.assoc] at hxy
  refine GroupScheme.kernel_hom_ext (prod.toOver_hom_ext hxy ?_)
  rw [← cancel_mono (Hom.toOverHom j)]
  exact mul_left_cancel ((comp_kernel_ι_fst_comp_mul_snd_comp_eq_one i j x).trans
    (hxy ▸ comp_kernel_ι_fst_comp_mul_snd_comp_eq_one i j y).symm)

/-- If `i : B ⟶ A` is a monomorphism, then the second projection embeds the kernel of the addition
map `B × C ⟶ A`, `(b, c) ↦ i b + j c`, in `C`. -/
theorem mono_kernel_ι_comp_snd [Mono (Hom.toOverHom i)] :
    Mono ((kernel.ι ((prod.fst B C ≫ i) * (prod.snd B C ≫ j)).hom.hom).hom.hom ≫
      Hom.toOverHom (prod.snd B C)) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  rw [← Category.assoc, ← Category.assoc] at hxy
  refine GroupScheme.kernel_hom_ext (prod.toOver_hom_ext ?_ hxy)
  rw [← cancel_mono (Hom.toOverHom i)]
  exact mul_right_cancel ((comp_kernel_ι_fst_comp_mul_snd_comp_eq_one i j x).trans
    (hxy ▸ comp_kernel_ι_fst_comp_mul_snd_comp_eq_one i j y).symm)

end Sum

/-! ### Complements and retractions up to isogeny -/

/-- If `i : B ⟶ A` has a retraction `r : A ⟶ B` up to multiplication by `n ≠ 0`, then there is an
abelian subvariety `j : C ⟶ A` such that `B × C ⟶ A`, `(b, c) ↦ i b + j c`, is an isogeny. The base
field is arbitrary. -/
theorem exists_isClosedImmersion_isIsogeny_prod_of_comp_eq_mulBy {i : B ⟶ A} {r : A ⟶ B} {n : ℤ}
    (hn : n ≠ 0) (h : i ≫ r = mulBy B n) :
    ∃ (C : AbelianVariety K) (j : C ⟶ A), IsClosedImmersion (Hom.toSchemeHom j) ∧
      IsIsogeny ((prod.fst B C ≫ i) * (prod.snd B C ≫ j)) := by
  -- `C` is the image of `g = [n] - i ∘ r`, which satisfies `g ∘ i = 0` and `r ∘ g = 0`.
  let g : A ⟶ A := mulBy A n / (r ≫ i)
  let j : image g ⟶ A := imageι g
  let q : A ⟶ image g := toImage g
  have hq : q ≫ j = g := toImage_imageι g
  have hj : IsClosedImmersion (Hom.toSchemeHom j) := inferInstance
  have hjmono {X : AbelianVariety K} {u v : X ⟶ image g} (huv : u ≫ j = v ≫ j) : u = v :=
    Hom.ext ((cancel_mono (Hom.toSchemeHom j)).mp (by simp only [← Hom.toSchemeHom_comp, huv]))
  have hig : i ≫ g = 1 := by
    simp only [g, Hom.comp_div, ← mulBy_comp, reassoc_of% h, div_self']
  have hgr : g ≫ r = 1 := by
    simp only [g, Hom.div_comp, Category.assoc, h, mulBy_comp, div_self']
  have hiq : i ≫ q = 1 := hjmono (by rw [Category.assoc, hq, hig, Hom.one_comp])
  have hjr : j ≫ r = 1 := by
    have : Epi (Hom.toSchemeHom q) :=
      _root_.AlgebraicGeometry.Flat.epi_of_flat_of_surjective (Hom.toSchemeHom (toImage g))
    refine Hom.ext ((cancel_epi (Hom.toSchemeHom q)).mp ?_)
    rw [← Hom.toSchemeHom_comp, ← Hom.toSchemeHom_comp, ← Category.assoc, hq, hgr, Hom.comp_one]
  have hjq : j ≫ q = mulBy (image g) n := hjmono (by
    rw [Category.assoc, hq, mulBy_comp]
    simp only [g, Hom.comp_div, reassoc_of% hjr, Hom.one_comp, div_one])
  -- The addition map `φ` and `(r, q)` are inverse to each other up to multiplication by `n`.
  let φ : prod B (image g) ⟶ A := (prod.fst B _ ≫ i) * (prod.snd B _ ≫ j)
  let ψ : A ⟶ prod B (image g) := prod.lift r q
  have hψφ : ψ ≫ φ = mulBy A n := by
    simp only [φ, ψ, Hom.comp_mul, reassoc_of% prod.lift_fst r q, reassoc_of% prod.lift_snd r q,
      hq, g, mul_div_cancel]
  have hφψ : φ ≫ ψ = mulBy _ n := by
    refine prod.hom_ext ?_ ?_
    · simp only [φ, ψ, Category.assoc, prod.lift_fst, Hom.mul_comp, h, hjr, Hom.comp_one, mul_one,
        mulBy_comp]
    · simp only [φ, ψ, Category.assoc, prod.lift_snd, Hom.mul_comp, hiq, hjq, Hom.comp_one, one_mul,
        mulBy_comp]
  refine ⟨image g, j, hj, ?_⟩
  have h₁ : IsIsogeny (φ ≫ ψ) := hφψ ▸ isIsogeny_mulBy _ hn
  have h₂ : IsIsogeny (ψ ≫ φ) := hψφ ▸ isIsogeny_mulBy _ hn
  have := h₂.surjective
  have : Surjective (Hom.toSchemeHom φ) := by
    rw [Hom.toSchemeHom_comp] at this
    exact .of_comp (Hom.toSchemeHom ψ) _
  exact ((isIsogeny_comp_iff φ ψ (dim_le_of_surjective φ)).mp h₁).1

/-- **Complements are retractions up to isogeny.** A homomorphism `i : B ⟶ A` of abelian varieties
over an arbitrary field has a complementary abelian subvariety `j : C ⟶ A`, for which
`B × C ⟶ A`, `(b, c) ↦ i b + j c`, is an isogeny, if and only if there are a homomorphism
`r : A ⟶ B` and an integer `n ≠ 0` such that `r ∘ i` is multiplication by `n`. -/
theorem exists_isClosedImmersion_isIsogeny_prod_iff (i : B ⟶ A) :
    (∃ (C : AbelianVariety K) (j : C ⟶ A), IsClosedImmersion (Hom.toSchemeHom j) ∧
      IsIsogeny ((prod.fst B C ≫ i) * (prod.snd B C ≫ j))) ↔
    ∃ (r : A ⟶ B) (n : ℤ), n ≠ 0 ∧ i ≫ r = mulBy B n := by
  refine ⟨?_, fun ⟨r, n, hn, h⟩ ↦ exists_isClosedImmersion_isIsogeny_prod_of_comp_eq_mulBy hn h⟩
  rintro ⟨C, j, -, hφ⟩
  obtain ⟨ψ, h, -⟩ := hφ.exists_comp_eq_mulBy_deg
  have hi : prod.lift (𝟙 B) 1 ≫ ((prod.fst B C ≫ i) * (prod.snd B C ≫ j)) = i := by
    simp only [Hom.comp_mul, reassoc_of% prod.lift_fst (𝟙 B) (1 : B ⟶ C),
      reassoc_of% prod.lift_snd (𝟙 B) (1 : B ⟶ C), Hom.one_comp, mul_one]
  refine ⟨ψ ≫ prod.fst B C, _, Int.natCast_ne_zero.mpr (deg_pos hφ).ne', ?_⟩
  calc i ≫ ψ ≫ prod.fst B C
      = prod.lift (𝟙 B) 1 ≫ (((prod.fst B C ≫ i) * (prod.snd B C ≫ j)) ≫ ψ) ≫ prod.fst B C := by
        simp only [← Category.assoc, hi]
    _ = mulBy B _ := by
        rw [h, mulBy_comp, ← Category.assoc, prod.lift_fst, Category.id_comp]

end TauCeti.AlgebraicGeometry.AbelianVariety
