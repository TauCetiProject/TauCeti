/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.LinearAlgebra.Submodule.Independent
public import TauCeti.LinearAlgebra.Submodule.Prod.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

/-!
# Type-1 modules over the specialized integral form

Let `U_k = k ⊗_A U_A` be the specialized integral form (`IntegralFormBaseChange D k`), for a field
`k` with an `A = ℤ[v, v⁻¹]`-algebra structure sending `v` to `q = laurentParameter k ∈ kˣ`. The
parameter `q` is arbitrary: it may be a root of unity of any order, and `k` may have any
characteristic. The `k`-structure on a `U_k`-module is required to be the restriction of the
`U_k`-structure (`IsScalarTower k U_k M`, a parameter of `SatisfiesWeightLaws` and
`IsTypeOneGrading`).

A *type-1 grading* of a `U_k`-module `M` (`IsTypeOneGrading`) is an internal direct sum
decomposition `M = ⊕_(μ ∈ X) M_μ` into `k`-subspaces satisfying the weight laws: for `m ∈ M_μ`,
* `K_y m = q^⟨μ, y⟩ m` for every `y ∈ Y`;
* `[K_y; c choose n] m = [⟨μ, y⟩ + c choose n]_q m` for every `y ∈ Y` and `c ∈ ℤ`, the signed
  Gaussian binomial `signedLaurentQuantumBinomial` specialized at `q`;
* `[Kᵢ; 0 choose n] m = [⟨μ, hᵢ⟩ choose n]_(qᵢ) m`, the signed Gaussian binomial at `qᵢ = q^(dᵢ)`;
* `Eᵢ^(r) M_μ ⊆ M_(μ + rαᵢ)` and `Fᵢ^(r) M_μ ⊆ M_(μ - rαᵢ)`.
These are the images in `U_k` of the generators of `U_A`, so the laws pin down the action of the
torus of `U_k` on each `M_μ` and the weight shifts of its divided powers. The grading is part of
the data; a `k`-linear map is *graded* when it sends `M_μ` into `N_μ` for every `μ`, and a
subspace `N` is *homogeneous* when it is the sum `⨆ μ, N ⊓ M_μ` of its intersections with the
graded pieces.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws`: the weight laws for a family of
  subspaces.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneGrading`: an internal direct sum decomposition
  satisfying the weight laws.

## Main results

* `IsTypeOneGrading.submodule`, `IsTypeOneGrading.quotient`, `IsTypeOneGrading.prod`: homogeneous
  `U_k`-submodules and quotients by homogeneous `U_k`-submodules of type-1 modules, and products
  of two type-1 modules, are type-1, with the induced gradings.
* `IsTypeOneGrading.ker_le_iSup_inf`, `IsTypeOneGrading.range_le_iSup_inf`: the kernel and the
  image of a graded map of type-1 modules are homogeneous.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapter 3 and 31.1.3.
-/

public section

open LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

variable (D) (M : Type*) [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]

/-- The weight laws for a family `M_μ` of `k`-subspaces of a `U_k`-module: on `M_μ`, `K_y` acts by
`q^⟨μ, y⟩`, `[K_y; c choose n]` by `[⟨μ, y⟩ + c choose n]_q`, `[Kᵢ; 0 choose n]` by
`[⟨μ, hᵢ⟩ choose n]_(qᵢ)`, and `Eᵢ^(r)`, `Fᵢ^(r)` shift the weight by `±rαᵢ`. -/
structure SatisfiesWeightLaws [IsScalarTower k (IntegralFormBaseChange D k) M]
    (w : X → Submodule k M) : Prop where
  k_smul {μ : X} {m : M} (hm : m ∈ w μ) (y : Y) :
    specializedK D k y • m = laurentParameter k ^ D.pairing μ y • m
  toralBinomial_smul {μ : X} {m : M} (hm : m ∈ w μ) (y : Y) (c : ℤ) (n : ℕ) :
    specializedToralBinomial D k y c n • m =
      algebraMap ℤ[T;T⁻¹] k (signedLaurentQuantumBinomial (D.pairing μ y + c) n) • m
  simpleToralBinomial_smul {μ : X} {m : M} (hm : m ∈ w μ) (i : ι) (n : ℕ) :
    specializedSimpleToralBinomial D k i n • m =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (signedLaurentQuantumBinomial (D.pairing μ (D.coroot i)) n) • m
  dividedE_smul_mem {μ : X} {m : M} (hm : m ∈ w μ) (i : ι) (r : ℕ) :
    specializedDividedE D k i r • m ∈ w (μ + r • D.root i)
  dividedF_smul_mem {μ : X} {m : M} (hm : m ∈ w μ) (i : ι) (r : ℕ) :
    specializedDividedF D k i r • m ∈ w (μ - r • D.root i)

variable [IsScalarTower k (IntegralFormBaseChange D k) M] {D M}

variable {M' : Type*} [AddCommGroup M'] [Module k M'] [Module (IntegralFormBaseChange D k) M']
  [IsScalarTower k (IntegralFormBaseChange D k) M']

/-- The weight laws pass to the images under a `U_k`-linear map. -/
theorem SatisfiesWeightLaws.map {w : X → Submodule k M} (h : SatisfiesWeightLaws D M w)
    (g : M →ₗ[IntegralFormBaseChange D k] M') :
    SatisfiesWeightLaws D M' fun μ => (w μ).map (g.restrictScalars k) where
  k_smul := by
    rintro μ _ ⟨m, hm, rfl⟩ y
    simp only [LinearMap.coe_restrictScalars, ← map_smul, h.k_smul hm, LinearMap.map_smul_of_tower]
  toralBinomial_smul := by
    rintro μ _ ⟨m, hm, rfl⟩ y c n
    simp only [LinearMap.coe_restrictScalars, ← map_smul, h.toralBinomial_smul hm,
      LinearMap.map_smul_of_tower]
  simpleToralBinomial_smul := by
    rintro μ _ ⟨m, hm, rfl⟩ i n
    simp only [LinearMap.coe_restrictScalars, ← map_smul, h.simpleToralBinomial_smul hm,
      LinearMap.map_smul_of_tower]
  dividedE_smul_mem := by
    rintro μ _ ⟨m, hm, rfl⟩ i r
    exact ⟨_, h.dividedE_smul_mem hm i r, by simp⟩
  dividedF_smul_mem := by
    rintro μ _ ⟨m, hm, rfl⟩ i r
    exact ⟨_, h.dividedF_smul_mem hm i r, by simp⟩

/-- The weight laws pass to the preimages under an injective `U_k`-linear map. -/
theorem SatisfiesWeightLaws.comap {w : X → Submodule k M} (h : SatisfiesWeightLaws D M w)
    (g : M' →ₗ[IntegralFormBaseChange D k] M) (hg : Function.Injective g) :
    SatisfiesWeightLaws D M' fun μ => (w μ).comap (g.restrictScalars k) where
  k_smul hm y := hg (by
    simpa [LinearMap.map_smul_of_tower] using h.k_smul hm y)
  toralBinomial_smul hm y c n := hg (by
    simpa [LinearMap.map_smul_of_tower] using h.toralBinomial_smul hm y c n)
  simpleToralBinomial_smul hm i n := hg (by
    simpa [LinearMap.map_smul_of_tower] using h.simpleToralBinomial_smul hm i n)
  dividedE_smul_mem hm i r := by simpa using h.dividedE_smul_mem hm i r
  dividedF_smul_mem hm i r := by simpa using h.dividedF_smul_mem hm i r

/-- The weight laws pass to products. -/
theorem SatisfiesWeightLaws.prod {w : X → Submodule k M} {w' : X → Submodule k M'}
    (h : SatisfiesWeightLaws D M w) (h' : SatisfiesWeightLaws D M' w') :
    SatisfiesWeightLaws D (M × M') fun μ => (w μ).prod (w' μ) where
  k_smul hm y := Prod.ext (h.k_smul hm.1 y) (h'.k_smul hm.2 y)
  toralBinomial_smul hm y c n :=
    Prod.ext (h.toralBinomial_smul hm.1 y c n) (h'.toralBinomial_smul hm.2 y c n)
  simpleToralBinomial_smul hm i n :=
    Prod.ext (h.simpleToralBinomial_smul hm.1 i n) (h'.simpleToralBinomial_smul hm.2 i n)
  dividedE_smul_mem hm i r := ⟨h.dividedE_smul_mem hm.1 i r, h'.dividedE_smul_mem hm.2 i r⟩
  dividedF_smul_mem hm i r := ⟨h.dividedF_smul_mem hm.1 i r, h'.dividedF_smul_mem hm.2 i r⟩

variable [DecidableEq X]

variable (D M) in
/-- A type-1 grading of a `U_k`-module: an internal direct sum decomposition `M = ⊕ M_μ` into
`k`-subspaces satisfying the weight laws. -/
structure IsTypeOneGrading (w : X → Submodule k M) : Prop extends SatisfiesWeightLaws D M w where
  isInternal : DirectSum.IsInternal w

namespace IsTypeOneGrading

variable {w : X → Submodule k M}

theorem iSupIndep (h : IsTypeOneGrading D M w) : iSupIndep w :=
  h.isInternal.submodule_iSupIndep

theorem iSup_eq_top (h : IsTypeOneGrading D M w) : ⨆ μ, w μ = ⊤ :=
  h.isInternal.submodule_iSup_eq_top

/-- A `U_k`-submodule `N` of a type-1 module whose underlying subspace is homogeneous is a type-1
module, graded by the `N ∩ M_μ`. -/
theorem submodule (h : IsTypeOneGrading D M w)
    (N : Submodule (IntegralFormBaseChange D k) M)
    (hN : N.restrictScalars k ≤ ⨆ μ, N.restrictScalars k ⊓ w μ) :
    IsTypeOneGrading D N fun μ => (w μ).comap (N.subtype.restrictScalars k) where
  toSatisfiesWeightLaws := h.toSatisfiesWeightLaws.comap (M' := N) N.subtype N.injective_subtype
  isInternal := by
    -- `N.subtype.restrictScalars k` is `(N.restrictScalars k).subtype` on the same carrier `↥N`,
    -- definitionally, so the traces on `N.restrictScalars k` are the traces on `N`.
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨h.iSupIndep.comap_subtype (S := N.restrictScalars k), eq_top_iff.mpr fun x _ => ?_⟩
    obtain ⟨y, hy, hyx⟩ : (x : M) ∈ (⨆ μ, (w μ).comap (N.subtype.restrictScalars k)).map
        (N.subtype.restrictScalars k) := by
      rw [Submodule.map_iSup]
      simpa only [LinearMap.coe_restrictScalars, Submodule.map_comap_eq,
        LinearMap.range_restrictScalars, Submodule.range_subtype, inf_comm] using hN x.property
    rwa [Subtype.ext hyx] at hy

/-- The quotient of a type-1 module by a `U_k`-submodule whose underlying subspace is homogeneous
is a type-1 module, graded by the images of the `M_μ`. -/
theorem quotient (h : IsTypeOneGrading D M w)
    (N : Submodule (IntegralFormBaseChange D k) M)
    (hN : N.restrictScalars k ≤ ⨆ μ, N.restrictScalars k ⊓ w μ) :
    IsTypeOneGrading D (M ⧸ N) fun μ => (w μ).map (N.mkQ.restrictScalars k) where
  toSatisfiesWeightLaws := h.toSatisfiesWeightLaws.map N.mkQ
  isInternal := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨h.iSupIndep.map_of_ker_inf_iSup_le _ (inf_le_left.trans (by
        rwa [LinearMap.ker_restrictScalars, Submodule.ker_mkQ])), by
      rw [← Submodule.map_iSup, h.iSup_eq_top, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr N.mkQ_surjective⟩

/-- The product of two type-1 modules is a type-1 module, graded by the products `M_μ × M'_μ`. -/
theorem prod (h : IsTypeOneGrading D M w) {w' : X → Submodule k M'}
    (h' : IsTypeOneGrading D M' w') :
    IsTypeOneGrading D (M × M') fun μ => (w μ).prod (w' μ) where
  toSatisfiesWeightLaws := h.toSatisfiesWeightLaws.prod h'.toSatisfiesWeightLaws
  isInternal := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨h.iSupIndep.prod h'.iSupIndep, by
      rw [iSup_prod_submodule, h.iSup_eq_top, h'.iSup_eq_top, Submodule.prod_top]⟩

/-- The kernel of a graded map of type-1 modules is homogeneous. -/
theorem ker_le_iSup_inf (h : IsTypeOneGrading D M w) {w' : X → Submodule k M'}
    (h' : IsTypeOneGrading D M' w') (g : M →ₗ[IntegralFormBaseChange D k] M')
    (hg : ∀ μ, ∀ m ∈ w μ, g m ∈ w' μ) :
    (LinearMap.ker g).restrictScalars k ≤ ⨆ μ, (LinearMap.ker g).restrictScalars k ⊓ w μ := by
  rw [← LinearMap.ker_restrictScalars]
  exact (LinearMap.ker_eq_iSup_inf_of_map_le (g.restrictScalars k) h.iSup_eq_top h'.iSupIndep
    fun μ => Submodule.map_le_iff_le_comap.mpr fun m hm => hg μ m hm).le

/-- The image of a graded map of type-1 modules is homogeneous. -/
theorem range_le_iSup_inf (h : IsTypeOneGrading D M w) {w' : X → Submodule k M'}
    (g : M →ₗ[IntegralFormBaseChange D k] M') (hg : ∀ μ, ∀ m ∈ w μ, g m ∈ w' μ) :
    (LinearMap.range g).restrictScalars k ≤
      ⨆ μ, (LinearMap.range g).restrictScalars k ⊓ w' μ := by
  rintro _ ⟨m, rfl⟩
  refine Submodule.iSup_induction w (motive := fun m => g m ∈ _) (h.iSup_eq_top ▸ Submodule.mem_top)
    (fun μ m hm => Submodule.mem_iSup_of_mem μ ⟨⟨m, rfl⟩, hg μ m hm⟩) (by simp)
    (fun x y hx hy => by simpa using add_mem hx hy)

end IsTypeOneGrading

end QuantizedEnvelopingAlgebra

end TauCeti
