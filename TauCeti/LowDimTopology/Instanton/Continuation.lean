/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic.NoncommRing
public import TauCeti.LowDimTopology.Instanton.ReducedHomology

/-!
# Comparison maps of Frøyshov's reduced instanton homology

A continuation map, or more generally the map of a negative definite cobordism between integral
homology spheres, is a chain map `f : C → C'` between instanton complexes carrying reducible maps
`(δ, δ', ν)`; following Frøyshov, the maps of both complexes are written with the same letters.
It does not intertwine these maps exactly: counting trajectories on the cobordism with the
trivial connection at one end gives corrections `Δ : C₀ → R` and
`Δ' ∈ C'₅`, and moving the base point of the point class across the cobordism gives a homotopy
`K : Cᵢ → C'ᵢ₋₃`, subject to

`δ f = δ + Δ d`,  `f δ'(1) = δ'(1) + d Δ'`,  `ν f - f ν = 2 δ' Δ + 2 Δ' δ + d K + K d`.

Given the first two relations and the relations of `ReducibleMaps`, the coefficients `2` in the
third are the ones for which `ν f - f ν - 2 δ' Δ - 2 Δ' δ` commutes with the differentials, as the
null-homotopic map `d K + K d` does.

This file shows that such a map changes the iterates of Frøyshov's construction only
triangularly: on homology `δⱼ f_* = δⱼ + Σ_{k < j} δₖ aₖ` and `f_* δ'ⱼ = δ'ⱼ + Σ_{k < j} bₖ δ'ₖ`
for some scalars `aₖ`, `bₖ`. Consequently `f_*⁻¹ Z(I') = Z(I)` and `f_* B(I) = B(I')`, so `f`
induces a map `Î → Î'` of reduced homology that commutes with the point maps `u`, and that is
injective or surjective in every degree where `f_*` is. Since continuation maps are
quasi-isomorphisms, this is the independence of `Z(I)`, `B(I)`, `Î` and `u` from the choices
made to define them. The iterates `δ₀` and `δ'₀` are preserved exactly
(`TauCeti.Instanton.ReducibleMaps.Hom.homologyδ_zero_homologyMap`,
`TauCeti.Instanton.ReducibleMaps.Hom.homologyMap_homologyδ'_zero`); for the higher iterates this
file proves only the triangular formulas.

The corrections and the homotopy are recorded as families over all degrees that vanish off their
degree, like the reducible maps themselves, so that a morphism is determined by its data in the
geometric degrees.

## Main definitions and results

* `TauCeti.Instanton.ReducibleMaps.Hom`: a chain map with the corrections `Δ`, `Δ'` and `K`,
  with its identity `TauCeti.Instanton.ReducibleMaps.Hom.id` and composition
  `TauCeti.Instanton.ReducibleMaps.Hom.comp`.
* `TauCeti.Instanton.ReducibleMaps.Hom.exists_homologyδ_homologyMap`,
  `TauCeti.Instanton.ReducibleMaps.Hom.exists_homologyMap_homologyδ'`: the triangular change of
  the maps `δⱼ` and of the classes `δ'ⱼ`.
* `TauCeti.Instanton.ReducibleMaps.Hom.comap_homologyMap_reducedCycles`,
  `TauCeti.Instanton.ReducibleMaps.Hom.map_homologyMap_reducedBoundaries`: `f_*⁻¹ Z(I') = Z(I)`
  and `f_* B(I) = B(I')`.
* `TauCeti.Instanton.ReducibleMaps.Hom.mapReducedHomology`: the induced map `Î → Î'`, with
  `TauCeti.Instanton.ReducibleMaps.Hom.reducedPointMap_comp_mapReducedHomology`,
  `TauCeti.Instanton.ReducibleMaps.Hom.mapReducedHomology_injective` and
  `TauCeti.Instanton.ReducibleMaps.Hom.mapReducedHomology_surjective`.
* `TauCeti.Instanton.ReducibleMaps.Hom.mapReducedHomologyEquiv`: the isomorphism `Î ≃ Î'` in a
  degree where `f_*` is bijective, with
  `TauCeti.Instanton.ReducibleMaps.Hom.reducedPointMap_comp_mapReducedHomologyEquiv`.
* `TauCeti.Instanton.ReducibleMaps.Hom.mapReducedHomology_id`,
  `TauCeti.Instanton.ReducibleMaps.Hom.mapReducedHomology_comp`: functoriality of `Î`.

## References

* K. A. Frøyshov, *Equivariant aspects of Yang–Mills Floer theory*, Topology 41 (2002),
  Section 3: Lemma 1 and Theorems 6–8, in the dual cohomological convention.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Finset

namespace TauCeti.Instanton

namespace ReducibleMaps

variable {R : Type*} [Ring R] {C C' C'' : ChainComplex (ModuleCat R) (ZMod 8)}

/-- A **morphism of reducible maps** from `D` on `C` to `D'` on `C'`: a chain map `f : C → C'`
with corrections `Δ : C₀ → R`, `Δ' ∈ C'₅` and a homotopy `K : Cᵢ → C'ᵢ₋₃` such that
`δ f = δ + Δ d`, `f δ'(1) = δ'(1) + d Δ'` and `ν f - f ν = 2 δ' Δ + 2 Δ' δ + d K + K d`. Here
each of `δ`, `ν`, `δ'(1)` is that of `D` when it is a map out of `C` or an element of `C`, and
that of `D'` when it is a map out of `C'` or an element of `C'`. This is the algebraic structure
of the map of a continuation or of a negative definite cobordism between integral homology
spheres, whose corrections count trajectories on the cobordism with the trivial connection at one
end. -/
@[ext]
structure Hom (D : ReducibleMaps C) (D' : ReducibleMaps C') where
  /-- The chain map `f : C → C'`. -/
  f : C ⟶ C'
  /-- The correction `Δ : C₀ → R` of `δ`, zero outside degree `0`. -/
  Δ (i : ZMod 8) : C.X i →ₗ[R] R
  /-- The correction `Δ' ∈ C'₅` of `δ'(1)`, zero outside degree `5`. -/
  Δ' (i : ZMod 8) : C'.X i
  /-- The homotopy `K : Cᵢ → C'ⱼ`, zero unless `j = i - 3`. -/
  K (i j : ZMod 8) : C.X i →ₗ[R] C'.X j
  Δ_eq_zero (i : ZMod 8) (hi : i ≠ 0) : Δ i = 0
  Δ'_eq_zero (i : ZMod 8) (hi : i ≠ 5) : Δ' i = 0
  K_eq_zero (i j : ZMod 8) (hij : i ≠ j + 3) : K i j = 0
  /-- `δ f = δ + Δ d`. -/
  δ_comp_f (i : ZMod 8) :
    D'.δ i ∘ₗ (f.f i).hom = D.δ i + Δ (i - 1) ∘ₗ (C.d i (i - 1)).hom
  /-- `f δ'(1) = δ'(1) + d Δ'`. -/
  f_δ' (i : ZMod 8) : (f.f i).hom (D.δ' i) = D'.δ' i + (C'.d (i + 1) i).hom (Δ' (i + 1))
  /-- `ν f - f ν = 2 δ' Δ + 2 Δ' δ + d K + K d`, as maps `Cᵢ → C'ⱼ`. -/
  comm (i j : ZMod 8) :
    D'.ν i j ∘ₗ (f.f i).hom - (f.f j).hom ∘ₗ D.ν i j =
      2 • (Δ i).smulRight (D'.δ' j) + 2 • (D.δ i).smulRight (Δ' j) +
        ((C'.d (j + 1) j).hom ∘ₗ K i (j + 1) + K (i - 1) j ∘ₗ (C.d i (i - 1)).hom)

namespace Hom

variable {D : ReducibleMaps C} {D' : ReducibleMaps C'} {D'' : ReducibleMaps C''} (φ : Hom D D')

/-- `δ f = δ + Δ d` on an element. -/
lemma δ_f_apply (i : ZMod 8) (x : C.X i) :
    D'.δ i (φ.f.f i x) = D.δ i x + φ.Δ (i - 1) ((C.d i (i - 1)).hom x) :=
  LinearMap.congr_fun (φ.δ_comp_f i) x

/-- `ν f = f ν + 2 δ' Δ + 2 Δ' δ + d K + K d` on an element, for any presentation of the
degrees. -/
lemma ν_f_apply {i m n j : ZMod 8} (hm : m + 1 = i) (hn : j + 1 = n) (x : C.X i) :
    D'.ν i j (φ.f.f i x) = φ.f.f j (D.ν i j x) + (2 * φ.Δ i x) • D'.δ' j +
      (2 * D.δ i x) • φ.Δ' j + (C'.d n j).hom (φ.K i n x) + φ.K m j ((C.d i m).hom x) := by
  obtain rfl : m = i - 1 := eq_sub_of_add_eq hm
  subst hn
  have h := LinearMap.congr_fun (φ.comm i j) x
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply] at h
  rw [two_nsmul, two_nsmul] at h
  rw [mul_smul, mul_smul, two_smul, two_smul]
  exact (sub_eq_iff_eq_add.1 h).trans (by abel)

variable (D) in
/-- The identity morphism of reducible maps, with no corrections. -/
protected def id : Hom D D where
  f := 𝟙 C
  Δ _ := 0
  Δ' _ := 0
  K _ _ := 0
  Δ_eq_zero _ _ := rfl
  Δ'_eq_zero _ _ := rfl
  K_eq_zero _ _ _ := rfl
  δ_comp_f _ := by simp
  f_δ' _ := by simp
  comm _ _ := by simp

variable (D) in
@[simp] lemma id_f : (Hom.id D).f = 𝟙 C := (rfl)

variable (D) in
@[simp] lemma id_Δ (i : ZMod 8) : (Hom.id D).Δ i = 0 := (rfl)

variable (D) in
@[simp] lemma id_Δ' (i : ZMod 8) : (Hom.id D).Δ' i = 0 := (rfl)

variable (D) in
@[simp] lemma id_K (i j : ZMod 8) : (Hom.id D).K i j = 0 := (rfl)

/-- The composite `ψ φ` of morphisms of reducible maps, with corrections `Δ_φ + Δ_ψ f_φ` and
`f_ψ Δ'_φ + Δ'_ψ` and homotopy `K_ψ f_φ + f_ψ K_φ + 2 Δ'_ψ Δ_φ`. -/
def comp (ψ : Hom D' D'') (φ : Hom D D') : Hom D D'' where
  f := φ.f ≫ ψ.f
  Δ i := φ.Δ i + ψ.Δ i ∘ₗ (φ.f.f i).hom
  Δ' i := (ψ.f.f i).hom (φ.Δ' i) + ψ.Δ' i
  K i j := ψ.K i j ∘ₗ (φ.f.f i).hom + (ψ.f.f j).hom ∘ₗ φ.K i j +
    2 • (φ.Δ i).smulRight (ψ.Δ' j)
  Δ_eq_zero i hi := by rw [φ.Δ_eq_zero i hi, ψ.Δ_eq_zero i hi, LinearMap.zero_comp, add_zero]
  Δ'_eq_zero i hi := by rw [φ.Δ'_eq_zero i hi, ψ.Δ'_eq_zero i hi, map_zero, add_zero]
  K_eq_zero i j hij := by
    rw [φ.K_eq_zero i j hij, ψ.K_eq_zero i j hij]
    by_cases hi : i = 0
    · subst hi
      rw [ψ.Δ'_eq_zero j fun hj ↦ hij (by subst hj; decide)]
      simp
    · rw [φ.Δ_eq_zero i hi]
      simp
  δ_comp_f i := LinearMap.ext fun x ↦ by
    simp [ψ.δ_f_apply, φ.δ_f_apply, add_assoc, HomologicalComplex.Hom.comm_apply]
  f_δ' i := by
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, φ.f_δ',
      ψ.f_δ', map_add, HomologicalComplex.Hom.comm_apply]
    abel
  comm i j := LinearMap.ext fun x ↦ by
    have hψ := ψ.ν_f_apply (m := i - 1) (n := j + 1) (sub_add_cancel i 1) rfl (φ.f.f i x)
    have hφ := φ.ν_f_apply (m := i - 1) (n := j + 1) (sub_add_cancel i 1) rfl x
    -- Expand both relations; `δ f_φ = δ + Δ_φ d` and `f_ψ δ'(1) = δ'(1) + d Δ'_ψ` turn the
    -- cross terms into those of the composite.
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply, hψ, hφ, map_add,
      map_smul, ψ.f_δ', φ.δ_f_apply, HomologicalComplex.Hom.comm_apply, smul_add, add_smul,
      mul_smul, two_smul]
    abel

@[simp] lemma comp_f (ψ : Hom D' D'') : (ψ.comp φ).f = φ.f ≫ ψ.f := (rfl)

@[simp] lemma comp_Δ (ψ : Hom D' D'') (i : ZMod 8) :
    (ψ.comp φ).Δ i = φ.Δ i + ψ.Δ i ∘ₗ (φ.f.f i).hom := (rfl)

@[simp] lemma comp_Δ' (ψ : Hom D' D'') (i : ZMod 8) :
    (ψ.comp φ).Δ' i = (ψ.f.f i).hom (φ.Δ' i) + ψ.Δ' i := (rfl)

@[simp] lemma comp_K (ψ : Hom D' D'') (i j : ZMod 8) :
    (ψ.comp φ).K i j = ψ.K i j ∘ₗ (φ.f.f i).hom + (ψ.f.f j).hom ∘ₗ φ.K i j +
      2 • (φ.Δ i).smulRight (ψ.Δ' j) := (rfl)

/-- On chains, `δ νᵏ f` differs from `δ νᵏ` by a combination of the lower iterates `δ νˡ`,
`l < k`, and a map vanishing on cycles. -/
theorem exists_δIter_f (k : ℕ) (i : ZMod 8) :
    ∃ (a : ℕ → R) (G : C.X (i - 1) →ₗ[R] R), ∀ x : C.X i,
      D'.δIter k i (φ.f.f i x) =
        D.δIter k i x + ∑ l ∈ range k, D.δIter l i x * a l + G ((C.d i (i - 1)).hom x) := by
  induction k generalizing i with
  | zero => exact ⟨0, φ.Δ (i - 1), fun x ↦ by simp [φ.δ_f_apply]⟩
  | succ k ih =>
    obtain ⟨a, G, h⟩ := ih (i - 4)
    -- `ν f x = f ν x + (2 Δ x) δ' + (2 δ x) Δ' + d K x + K d x`; then `δ νᵏ` kills `δ'` and
    -- `d K x`, and `G (d ν x) = G (ν d x) - 2 δ(x) G(δ')`.
    refine ⟨fun l ↦ Nat.casesOn l
        (2 * D'.δIter k (i - 4) (φ.Δ' (i - 4)) - 2 * G (D.δ' (i - 4 - 1))) a,
      G ∘ₗ D.ν (i - 1) (i - 4 - 1) + D'.δIter k (i - 4) ∘ₗ φ.K (i - 1) (i - 4), fun x ↦ ?_⟩
    have hν := φ.ν_f_apply (m := i - 1) (n := i - 4 + 1) (sub_add_cancel i 1) rfl x
    have hd := D.d_ν_apply (m := i - 1) (n := i - 4) (j := i - 4 - 1) (sub_add_cancel i 1)
      (sub_add_cancel _ 1) x
    rw [δIter_succ, LinearMap.comp_apply, hν]
    simp only [map_add, map_smul, smul_eq_mul, δIter_δ', δIter_d, mul_zero, add_zero, h, hd,
      map_sub, LinearMap.add_apply, LinearMap.comp_apply, sum_range_succ', δIter_succ,
      δIter_zero, Nat.rec_zero]
    noncomm_ring

/-- On chains, `f νᵏ δ'(1)` differs from `νᵏ δ'(1)` by a combination of the lower iterates
`νˡ δ'(1)`, `l < k`, and a boundary. -/
theorem exists_f_δ'Iter (k : ℕ) (i : ZMod 8) :
    ∃ (b : ℕ → R) (y : C'.X (i + 1)),
      φ.f.f i (D.δ'Iter k i) =
        D'.δ'Iter k i + ∑ l ∈ range k, b l • D'.δ'Iter l i + (C'.d (i + 1) i).hom y := by
  induction k generalizing i with
  | zero => exact ⟨0, φ.Δ' (i + 1), by simp [φ.f_δ']⟩
  | succ k ih =>
    obtain ⟨b, y, h⟩ := ih (i + 4)
    -- `f ν z = ν f z - (2 Δ z) δ' - d K z` for the cycle `z = νᵏ δ'(1)`, on which `δ` vanishes,
    -- and `ν (d y) = d (ν y) + (2 δ y) δ'`.
    refine ⟨fun l ↦ Nat.casesOn l
        (2 * D'.δ (i + 4 + 1) y - 2 * φ.Δ (i + 4) (D.δ'Iter k (i + 4))) b,
      D'.ν (i + 4 + 1) (i + 1) y - φ.K (i + 4) (i + 1) (D.δ'Iter k (i + 4)), ?_⟩
    have hν := φ.ν_f_apply (m := i + 4 - 1) (n := i + 1) (sub_add_cancel _ 1) rfl
      (D.δ'Iter k (i + 4))
    have hd := D'.ν_d_apply (i := i + 4 + 1) (m := i + 4) (n := i + 1) (j := i) rfl rfl y
    have hδ : D.δ (i + 4) (D.δ'Iter k (i + 4)) = 0 := by
      rw [← δIter_zero, δIter_δ'Iter]
    have hf : φ.f.f i (D.ν (i + 4) i (D.δ'Iter k (i + 4))) =
        D'.ν (i + 4) i (φ.f.f (i + 4) (D.δ'Iter k (i + 4))) -
          (2 * φ.Δ (i + 4) (D.δ'Iter k (i + 4))) • D'.δ' i -
          (2 * D.δ (i + 4) (D.δ'Iter k (i + 4))) • φ.Δ' i -
          (C'.d (i + 1) i).hom (φ.K (i + 4) (i + 1) (D.δ'Iter k (i + 4))) -
          φ.K (i + 4 - 1) i ((C.d (i + 4) (i + 4 - 1)).hom (D.δ'Iter k (i + 4))) := by
      rw [hν]; abel
    rw [D.δ'Iter_succ k rfl, hf, h]
    simp only [map_add, map_sum, map_smul, hd, d_δ'Iter, map_zero, hδ, mul_zero, zero_smul,
      ← D'.δ'Iter_succ _ (rfl : i + 4 = i + 4), sum_range_succ', δ'Iter_zero, map_sub,
      sub_zero, Nat.rec_zero]
    simp only [sub_smul, mul_smul, two_smul]
    abel

/-! ### The triangular change of the iterates on homology -/

/-- **Triangular change of the maps `δⱼ`**: `δⱼ f_* = δⱼ + Σ_{k < j} δₖ aₖ` for some scalars
`aₖ`. -/
theorem exists_homologyδ_homologyMap (k : ℕ) (i : ZMod 8) :
    ∃ a : ℕ → R, ∀ x : C.homology i,
      D'.homologyδ k i (homologyMap φ.f i x) =
        D.homologyδ k i x + ∑ l ∈ range k, D.homologyδ l i x * a l := by
  obtain ⟨a, G, h⟩ := φ.exists_δIter_f k i
  refine ⟨a, fun x ↦ ?_⟩
  obtain ⟨z, rfl⟩ := C.moduleCatKerHomologyClass_surjective (ChainComplex.next _ i) x
  simp only [homologyMap_moduleCatKerHomologyClass, homologyδ_moduleCatKerHomologyClass, h,
    LinearMap.mem_ker.1 z.property, map_zero, add_zero]

/-- **Triangular change of the classes `δ'ⱼ`**: `f_* δ'ⱼ = δ'ⱼ + Σ_{k < j} bₖ δ'ₖ` for some
scalars `bₖ`. -/
theorem exists_homologyMap_homologyδ' (k : ℕ) (i : ZMod 8) :
    ∃ b : ℕ → R, homologyMap φ.f i (D.homologyδ' k i) =
      D'.homologyδ' k i + ∑ l ∈ range k, b l • D'.homologyδ' l i := by
  obtain ⟨b, y, h⟩ := φ.exists_f_δ'Iter k i
  refine ⟨b, ?_⟩
  have hy : C'.moduleCatKerHomologyClass (ChainComplex.next _ i)
      ⟨(C'.d (i + 1) i).hom y, C'.d_comp_d_apply _ _ _ y⟩ = 0 :=
    (C'.exact_inclusion_moduleCatKerHomologyClass _ (ChainComplex.prev _ i) _).2
      ⟨⟨_, y, rfl⟩, rfl⟩
  have hz : (⟨φ.f.f i (D.δ'Iter k i), φ.f.d_apply_eq_zero_of_d_apply_eq_zero i (i - 1) _
      (D.d_δ'Iter k i (i - 1))⟩ : LinearMap.ker (C'.d i (i - 1)).hom) =
      ⟨D'.δ'Iter k i, D'.d_δ'Iter k i (i - 1)⟩ +
        ∑ l ∈ range k, b l • ⟨D'.δ'Iter l i, D'.d_δ'Iter l i (i - 1)⟩ +
          ⟨(C'.d (i + 1) i).hom y, C'.d_comp_d_apply _ _ _ y⟩ :=
    Subtype.ext (by simp [h])
  rw [homologyδ'_def, homologyMap_moduleCatKerHomologyClass, hz, map_add, map_add, map_sum, hy,
    add_zero]
  simp only [map_smul, ← homologyδ'_def]

/-- `δ₀ f_* = δ₀`. -/
@[simp]
theorem homologyδ_zero_homologyMap (i : ZMod 8) (x : C.homology i) :
    D'.homologyδ 0 i (homologyMap φ.f i x) = D.homologyδ 0 i x := by
  obtain ⟨a, h⟩ := φ.exists_homologyδ_homologyMap 0 i
  simpa using h x

/-- `f_* δ'₀ = δ'₀`. -/
@[simp]
theorem homologyMap_homologyδ'_zero (i : ZMod 8) :
    homologyMap φ.f i (D.homologyδ' 0 i) = D'.homologyδ' 0 i := by
  obtain ⟨b, h⟩ := φ.exists_homologyMap_homologyδ' 0 i
  simpa using h

/-! ### Invariance of the reduced subquotient -/

/-- `f_*⁻¹ Z(I') = Z(I)`: a class lies in `Z(I)` exactly when its image lies in `Z(I')`. -/
theorem comap_homologyMap_reducedCycles (i : ZMod 8) :
    (D'.reducedCycles i).comap (homologyMap φ.f i).hom = D.reducedCycles i := by
  ext x
  simp only [Submodule.mem_comap, mem_reducedCycles_iff]
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · induction k using Nat.strong_induction_on with
    | _ k ih =>
      obtain ⟨a, ha⟩ := φ.exists_homologyδ_homologyMap k i
      have hk := ha x
      rw [h k, sum_eq_zero fun l hl ↦ by rw [ih l (mem_range.1 hl),
        zero_mul], add_zero] at hk
      exact hk.symm
  · obtain ⟨a, ha⟩ := φ.exists_homologyδ_homologyMap k i
    rw [ha, h k, sum_eq_zero fun l _ ↦ by rw [h l, zero_mul], add_zero]

/-- `f_* B(I) = B(I')`. -/
theorem map_homologyMap_reducedBoundaries (i : ZMod 8) :
    (D.reducedBoundaries i).map (homologyMap φ.f i).hom = D'.reducedBoundaries i := by
  refine le_antisymm ?_ (D'.reducedBoundaries_le_iff.2 fun k ↦ ?_)
  · rw [reducedBoundaries_def, Submodule.map_span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨b, hb⟩ := φ.exists_homologyMap_homologyδ' k i
    rw [hb]
    exact add_mem (D'.homologyδ'_mem_reducedBoundaries k i)
      (sum_mem fun l _ ↦ Submodule.smul_mem _ _ (D'.homologyδ'_mem_reducedBoundaries l i))
  · induction k using Nat.strong_induction_on with
    | _ k ih =>
      obtain ⟨b, hb⟩ := φ.exists_homologyMap_homologyδ' k i
      rw [eq_sub_of_add_eq hb.symm]
      exact sub_mem (Submodule.mem_map_of_mem
        (D.homologyδ'_mem_reducedBoundaries k i))
        (sum_mem fun l hl ↦ Submodule.smul_mem _ _ (ih l (mem_range.1 hl)))

/-- The map `Î → Î'` of reduced homology induced by a morphism of reducible maps. -/
def mapReducedHomology (i : ZMod 8) : D.reducedHomology i →ₗ[R] D'.reducedHomology i :=
  Submodule.mapQ _ _
    ((homologyMap φ.f i).hom.restrict fun _ hx ↦ (φ.comap_homologyMap_reducedCycles i).ge hx)
    fun _ hx ↦ (φ.map_homologyMap_reducedBoundaries i).le (Submodule.mem_map_of_mem hx)

/-- `f̂ [x] = [f_* x]` for a class `x ∈ Z(I)`. -/
@[simp]
theorem mapReducedHomology_mk {i : ZMod 8} (x : D.reducedCycles i) :
    φ.mapReducedHomology i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨homologyMap φ.f i x,
        (φ.comap_homologyMap_reducedCycles i).ge x.property⟩ :=
  Submodule.mapQ_apply _ _ _ _

/-- `f̂` sends the class of a cycle `z` to the class of `f z`. -/
lemma mapReducedHomology_mk_moduleCatKerHomologyClass {i : ZMod 8}
    (z : LinearMap.ker (C.d i (i - 1)).hom)
    (hz : C.moduleCatKerHomologyClass (ChainComplex.next _ i) z ∈ D.reducedCycles i) :
    φ.mapReducedHomology i
        (Submodule.Quotient.mk ⟨C.moduleCatKerHomologyClass (ChainComplex.next _ i) z, hz⟩) =
      Submodule.Quotient.mk ⟨C'.moduleCatKerHomologyClass (ChainComplex.next _ i)
        ⟨φ.f.f i z, φ.f.d_apply_eq_zero_of_d_apply_eq_zero i (i - 1) z
          (LinearMap.mem_ker.1 z.property)⟩,
        homologyMap_moduleCatKerHomologyClass (ChainComplex.next _ i) φ.f z ▸
          (φ.comap_homologyMap_reducedCycles i).ge hz⟩ := by
  rw [mapReducedHomology_mk]
  congr 2
  exact homologyMap_moduleCatKerHomologyClass _ φ.f z

/-- **The reduced map commutes with the point maps**: `u' f̂ = f̂ u`. -/
theorem reducedPointMap_comp_mapReducedHomology (i : ZMod 8) :
    D'.reducedPointMap i ∘ₗ φ.mapReducedHomology i =
      φ.mapReducedHomology (i - 4) ∘ₗ D.reducedPointMap i := by
  -- On a cycle `z` with class in `Z(I)`, `ν f z - f ν z = 2 Δ(z) δ'(1) + d K z`, whose class
  -- `2 Δ(z) δ'₀` lies in `B(I')`.
  refine Submodule.linearMap_qext _ (LinearMap.ext fun ⟨x, hx⟩ ↦ ?_)
  obtain ⟨z, rfl⟩ := C.moduleCatKerHomologyClass_surjective (ChainComplex.next _ i) x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, reducedPointMap_mk,
    mapReducedHomology_mk_moduleCatKerHomologyClass]
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
    ← map_sub, ← Submodule.mem_comap, comap_reducedBoundaries]
  have hδ : D.δ i z = 0 := by
    rw [← δIter_zero, ← homologyδ_moduleCatKerHomologyClass]
    exact D.mem_reducedCycles_iff.1 hx 0
  have hν := φ.ν_f_apply (m := i - 1) (n := i - 4 + 1) (sub_add_cancel i 1) rfl z
  rw [LinearMap.mem_ker.1 z.property, map_zero, hδ, mul_zero, zero_smul, add_zero,
    add_zero] at hν
  -- The difference of the two representing cycles is `(2 Δ z) δ'(1) + d (K z)`.
  have key (w : LinearMap.ker (C'.d (i - 4) (i - 4 - 1)).hom)
      (hw : (w : C'.X (i - 4)) = (2 * φ.Δ i z) • D'.δ' (i - 4) +
        (C'.d (i - 4 + 1) (i - 4)).hom (φ.K i (i - 4 + 1) z)) :
      w ∈ Submodule.span R (Set.range fun k ↦ ⟨D'.δ'Iter k (i - 4), D'.d_δ'Iter k _ _⟩) ⊔
        LinearMap.range (Submodule.inclusion (C'.range_d_le_ker_d (i - 4) (i - 4 + 1)
          (i - 4 - 1))) := by
    have hw' : w = (2 * φ.Δ i z) • ⟨D'.δ'Iter 0 (i - 4), D'.d_δ'Iter 0 _ _⟩ +
        Submodule.inclusion (C'.range_d_le_ker_d (i - 4) (i - 4 + 1) (i - 4 - 1))
          ⟨_, φ.K i (i - 4 + 1) z, rfl⟩ :=
      Subtype.ext (by simpa using hw)
    rw [hw']
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)))
      (Submodule.mem_sup_right (LinearMap.mem_range_self _ _))
  exact key _ (by simp only [Submodule.coe_sub, hν]; abel)

/-- In a degree where `f_*` is injective on homology, the induced map `Î → Î'` is injective. -/
theorem mapReducedHomology_injective {i : ZMod 8}
    (h : Function.Injective (homologyMap φ.f i)) :
    Function.Injective (φ.mapReducedHomology i) := by
  -- A class of `Z(I)` whose image lies in `B(I') = f_* B(I)` lies in `B(I)`.
  refine (injective_iff_map_eq_zero _).2 fun q hq ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [mapReducedHomology_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.subtype_apply, ← φ.map_homologyMap_reducedBoundaries i] at hq
  obtain ⟨y, hy, hyx⟩ := hq
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply, ← h hyx]
  exact hy

/-- In a degree where `f_*` is surjective on homology, the induced map `Î → Î'` is surjective. -/
theorem mapReducedHomology_surjective {i : ZMod 8}
    (h : Function.Surjective (homologyMap φ.f i)) :
    Function.Surjective (φ.mapReducedHomology i) := by
  -- A preimage of a class of `Z(I')` lies in `Z(I)`.
  intro q
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨x, rfl⟩ := h y
  exact ⟨Submodule.Quotient.mk ⟨x, (φ.comap_homologyMap_reducedCycles i).le hy⟩,
    φ.mapReducedHomology_mk _⟩

/-- In a degree where `f_*` is bijective on homology, for instance for a quasi-isomorphism, the
induced map is an isomorphism `Î ≃ Î'`. -/
def mapReducedHomologyEquiv {i : ZMod 8} (h : Function.Bijective (homologyMap φ.f i)) :
    D.reducedHomology i ≃ₗ[R] D'.reducedHomology i :=
  LinearEquiv.ofBijective (φ.mapReducedHomology i)
    ⟨φ.mapReducedHomology_injective h.1, φ.mapReducedHomology_surjective h.2⟩

@[simp]
theorem coe_mapReducedHomologyEquiv {i : ZMod 8} (h : Function.Bijective (homologyMap φ.f i)) :
    ⇑(φ.mapReducedHomologyEquiv h) = φ.mapReducedHomology i :=
  funext fun _ ↦ LinearEquiv.ofBijective_apply _ _

/-- The isomorphism `Î ≃ Î'` carries the point map `u` to `u'`. -/
theorem reducedPointMap_comp_mapReducedHomologyEquiv {i : ZMod 8}
    (h : Function.Bijective (homologyMap φ.f i))
    (h' : Function.Bijective (homologyMap φ.f (i - 4))) :
    D'.reducedPointMap i ∘ₗ (φ.mapReducedHomologyEquiv h).toLinearMap =
      (φ.mapReducedHomologyEquiv h').toLinearMap ∘ₗ D.reducedPointMap i :=
  φ.reducedPointMap_comp_mapReducedHomology i

/-! ### Functoriality -/

/-- The identity induces the identity of `Î`. -/
@[simp]
theorem mapReducedHomology_id (i : ZMod 8) :
    (Hom.id D).mapReducedHomology i = LinearMap.id :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ by simp)

/-- The map of reduced homology induced by a composite is the composite of the induced maps. -/
@[simp]
theorem mapReducedHomology_comp (ψ : Hom D' D'') (i : ZMod 8) :
    (ψ.comp φ).mapReducedHomology i = ψ.mapReducedHomology i ∘ₗ φ.mapReducedHomology i :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ by simp [homologyMap_comp])

/-- The identity induces the identity isomorphism of `Î`. -/
@[simp]
theorem mapReducedHomologyEquiv_id {i : ZMod 8}
    (h : Function.Bijective (homologyMap (Hom.id D).f i)) :
    (Hom.id D).mapReducedHomologyEquiv h = LinearEquiv.refl R _ :=
  LinearEquiv.ext fun _ ↦ by simp

/-- The isomorphism of reduced homology induced by a composite is the composite of the induced
isomorphisms. -/
theorem mapReducedHomologyEquiv_comp (ψ : Hom D' D'') {i : ZMod 8}
    (h : Function.Bijective (homologyMap (ψ.comp φ).f i))
    (hφ : Function.Bijective (homologyMap φ.f i)) (hψ : Function.Bijective (homologyMap ψ.f i)) :
    (ψ.comp φ).mapReducedHomologyEquiv h =
      (φ.mapReducedHomologyEquiv hφ).trans (ψ.mapReducedHomologyEquiv hψ) :=
  LinearEquiv.ext fun _ ↦ by simp

end Hom

end ReducibleMaps

end TauCeti.Instanton
