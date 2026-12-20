/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Submodule.Independent
public import TauCeti.LinearAlgebra.Submodule.Prod.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm

/-!
# Type-1 modules over the specialized integral form

Let `A = ℤ[v, v⁻¹]` and let `U_A = integralForm D ℚ(v)` be Lusztig's integral form inside
`U_v = QuantizedEnvelopingAlgebra D v` over the field of fractions `ℚ(v) = FractionRing A`. For a
field `k` with an `A`-algebra structure, sending `v` to `q = laurentParameter k ∈ kˣ`, the
specialized algebra is `U_k = k ⊗_A U_A` (`IntegralFormBaseChange D k`). The parameter `q` is
arbitrary: it may be a root of unity of any order, and `k` may have any characteristic. Taking
`U_A` inside `U_v` over `ℚ(v)`, where `v` is not a root of unity, rather than over an arbitrary
`A`-algebra field, keeps the divided powers and binomials of `U_A` from degenerating before they are
specialized.

The `k`-structure on a `U_k`-module is required to be the restriction of the `U_k`-structure
(`IsScalarTower k U_k M`, a parameter of `WeightLaws` and `IsTypeOneGrading`).

A *type-1 grading* of a `U_k`-module `M` (`IsTypeOneGrading`) is an internal direct sum
decomposition `M = ⊕_(μ ∈ X) M_μ` into `k`-subspaces satisfying the weight laws: for `m ∈ M_μ`,
* `K_y m = q^⟨μ, y⟩ m` for every `y ∈ Y`;
* `[K_y; c choose n] m = [⟨μ, y⟩ + c choose n]_q m` for every `y ∈ Y` and `c ∈ ℤ`, the signed
  Gaussian binomial `signedLaurentQuantumBinomial` specialized at `q`;
* `[Kᵢ; 0 choose n] m = [⟨μ, hᵢ⟩ choose n]_(qᵢ) m`, the signed Gaussian binomial at `qᵢ = q^(dᵢ)`;
* `Eᵢ^(r) M_μ ⊆ M_(μ + rαᵢ)` and `Fᵢ^(r) M_μ ⊆ M_(μ - rαᵢ)`.
These are the images in `U_k` of the generators of `U_A`, so the laws pin down the action of the
torus of `U_k` on each `M_μ` and the weight shifts of its divided powers. The grading is part of
the data; a `k`-linear map is *graded* when it sends `M_μ` into `N_μ` for every `μ`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IntegralFormBaseChange D k`: `U_k = k ⊗_A U_A`, with the
  images `specializedK`, `specializedToralBinomial`, `specializedSimpleToralBinomial`,
  `specializedDividedE` and `specializedDividedF` of the generators of `U_A`.
* `TauCeti.QuantizedEnvelopingAlgebra.WeightLaws`: the weight laws for a family of subspaces.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneGrading`: an internal direct sum decomposition
  satisfying the weight laws.
* `TauCeti.QuantizedEnvelopingAlgebra.IsGradedSubmodule`: a subspace that is the sum of its
  intersections with the graded pieces.

## Main results

* `IsTypeOneGrading.submodule`, `IsTypeOneGrading.quotient`, `IsTypeOneGrading.prod`: graded
  `U_k`-submodules and quotients by graded `U_k`-submodules of type-1 modules, and products of two
  type-1 modules, are type-1, with the induced gradings.
* `IsTypeOneGrading.isGradedSubmodule_ker`, `IsTypeOneGrading.isGradedSubmodule_range`: the kernel
  and the image of a graded map of type-1 modules are graded.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapter 3 and 31.1.3.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

/-! ### Graded subspaces -/

section Graded

variable {R M M' X : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M']

/-- A subspace `N` of a module with a family of subspaces `M_μ` is graded when it is the sum of
its intersections `N ∩ M_μ`. -/
def IsGradedSubmodule (w : X → Submodule R M) (N : Submodule R M) : Prop :=
  N ≤ ⨆ μ, N ⊓ w μ

theorem isGradedSubmodule_iff {w : X → Submodule R M} {N : Submodule R M} :
    IsGradedSubmodule w N ↔ N ≤ ⨆ μ, N ⊓ w μ := Iff.rfl

/-- The preimages in a graded subspace `N` of the graded pieces span `N`. -/
theorem iSup_comap_subtype_eq_top {w : X → Submodule R M} {N : Submodule R M}
    (hN : IsGradedSubmodule w N) : ⨆ μ, (w μ).comap N.subtype = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : (x : M) ∈ (⨆ μ, (w μ).comap N.subtype).map N.subtype := by
    rw [Submodule.map_iSup]
    simp_rw [Submodule.map_comap_subtype]
    exact hN x.property
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [Subtype.ext hyx] at hy

/-- The kernel of a map sending each `M_μ` into `N_μ` is graded, when the `M_μ` span and the
`N_μ` are independent. -/
theorem isGradedSubmodule_ker {w : X → Submodule R M} {w' : X → Submodule R M'}
    (hw : ⨆ μ, w μ = ⊤) (hw' : iSupIndep w') (g : M →ₗ[R] M')
    (hg : ∀ μ, ∀ m ∈ w μ, g m ∈ w' μ) : IsGradedSubmodule w (LinearMap.ker g) :=
  (LinearMap.ker_eq_iSup_inf_of_map_le g hw hw' fun μ =>
    Submodule.map_le_iff_le_comap.mpr fun m hm => hg μ m hm).le

/-- The image of a map sending each `M_μ` into `N_μ` is graded, when the `M_μ` span. -/
theorem isGradedSubmodule_range {w : X → Submodule R M} {w' : X → Submodule R M'}
    (hw : ⨆ μ, w μ = ⊤) (g : M →ₗ[R] M') (hg : ∀ μ, ∀ m ∈ w μ, g m ∈ w' μ) :
    IsGradedSubmodule w' (LinearMap.range g) := by
  rintro _ ⟨m, rfl⟩
  refine Submodule.iSup_induction w (motive := fun m => g m ∈ _) (hw ▸ Submodule.mem_top)
    (fun μ m hm => Submodule.mem_iSup_of_mem μ ⟨⟨m, rfl⟩, hg μ m hm⟩) (by simp)
    (fun x y hx hy => by simpa using add_mem hx hy)

end Graded

/-! ### The specialized integral form -/

section Specialization

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  (k : Type*) [Field k] [Algebra ℤ[T;T⁻¹] k]

/-- The specialized integral form `U_k = k ⊗_A U_A`, for a field `k` with an
`A = ℤ[v, v⁻¹]`-algebra structure, sending `v` to `q = laurentParameter k`. -/
abbrev IntegralFormBaseChange : Type _ := k ⊗[ℤ[T;T⁻¹]] integralForm D (FractionRing ℤ[T;T⁻¹])

/-- The map `U_A → U_k = k ⊗_A U_A`, `x ↦ 1 ⊗ x`. -/
noncomputable def specialize :
    integralForm D (FractionRing ℤ[T;T⁻¹]) →ₐ[ℤ[T;T⁻¹]] IntegralFormBaseChange D k :=
  Algebra.TensorProduct.includeRight

/-- The image `K_y ∈ U_k` of the toral generator `K_y`. -/
noncomputable def specializedK (y : Y) : IntegralFormBaseChange D k :=
  specialize D k
    ⟨QuantizedEnvelopingAlgebra.k D (laurentParameter (FractionRing ℤ[T;T⁻¹])) y,
      k_mem_integralForm y⟩

/-- The image `[K_y; c choose n] ∈ U_k` of the full-lattice toral binomial. -/
noncomputable def specializedToralBinomial (y : Y) (c : ℤ) (n : ℕ) :
    IntegralFormBaseChange D k :=
  specialize D k
    ⟨_, toralBinomial_mem_integralForm (D := D) (K := FractionRing ℤ[T;T⁻¹]) y c n⟩

/-- The image `[Kᵢ; 0 choose n] ∈ U_k` of the simple-coroot toral binomial, in `vᵢ`. -/
noncomputable def specializedSimpleToralBinomial (i : ι) (n : ℕ) :
    IntegralFormBaseChange D k :=
  specialize D k
    ⟨_, simpleToralBinomial_mem_integralForm (D := D) (K := FractionRing ℤ[T;T⁻¹]) i n⟩

/-- The image `Eᵢ^(r) ∈ U_k` of the divided power of `Eᵢ`, in `vᵢ`. -/
noncomputable def specializedDividedE (i : ι) (r : ℕ) : IntegralFormBaseChange D k :=
  specialize D k
    ⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := FractionRing ℤ[T;T⁻¹]) i r⟩

/-- The image `Fᵢ^(r) ∈ U_k` of the divided power of `Fᵢ`, in `vᵢ`. -/
noncomputable def specializedDividedF (i : ι) (r : ℕ) : IntegralFormBaseChange D k :=
  specialize D k
    ⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := FractionRing ℤ[T;T⁻¹]) i r⟩

/-- The specialized parameter `q = laurentParameter k`, as a unit of `k`. -/
noncomputable def laurentParameterUnit : kˣ :=
  Units.mk0 (laurentParameter k) (laurentParameter_ne_zero k)

@[simp] theorem val_laurentParameterUnit : (laurentParameterUnit k : k) = laurentParameter k :=
  (rfl)

variable {k} (M : Type*) [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]

/-- The weight laws for a family `M_μ` of `k`-subspaces of a `U_k`-module: on `M_μ`, `K_y` acts by
`q^⟨μ, y⟩`, `[K_y; c choose n]` by `[⟨μ, y⟩ + c choose n]_q`, `[Kᵢ; 0 choose n]` by
`[⟨μ, hᵢ⟩ choose n]_(qᵢ)`, and `Eᵢ^(r)`, `Fᵢ^(r)` shift the weight by `±rαᵢ`. -/
structure WeightLaws [IsScalarTower k (IntegralFormBaseChange D k) M] (w : X → Submodule k M) :
    Prop where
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
theorem WeightLaws.map {w : X → Submodule k M} (h : WeightLaws D M w)
    (g : M →ₗ[IntegralFormBaseChange D k] M') :
    WeightLaws D M' fun μ => (w μ).map (g.restrictScalars k) where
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
theorem WeightLaws.comap {w : X → Submodule k M} (h : WeightLaws D M w)
    (g : M' →ₗ[IntegralFormBaseChange D k] M) (hg : Function.Injective g) :
    WeightLaws D M' fun μ => (w μ).comap (g.restrictScalars k) where
  k_smul hm y := hg (by
    simpa [LinearMap.map_smul_of_tower] using h.k_smul hm y)
  toralBinomial_smul hm y c n := hg (by
    simpa [LinearMap.map_smul_of_tower] using h.toralBinomial_smul hm y c n)
  simpleToralBinomial_smul hm i n := hg (by
    simpa [LinearMap.map_smul_of_tower] using h.simpleToralBinomial_smul hm i n)
  dividedE_smul_mem hm i r := by simpa using h.dividedE_smul_mem hm i r
  dividedF_smul_mem hm i r := by simpa using h.dividedF_smul_mem hm i r

/-- The weight laws pass to products. -/
theorem WeightLaws.prod {w : X → Submodule k M} {w' : X → Submodule k M'}
    (h : WeightLaws D M w) (h' : WeightLaws D M' w') :
    WeightLaws D (M × M') fun μ => (w μ).prod (w' μ) where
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
structure IsTypeOneGrading (w : X → Submodule k M) : Prop extends WeightLaws D M w where
  isInternal : DirectSum.IsInternal w

namespace IsTypeOneGrading

variable {w : X → Submodule k M}

theorem iSupIndep (h : IsTypeOneGrading D M w) : iSupIndep w :=
  h.isInternal.submodule_iSupIndep

theorem iSup_eq_top (h : IsTypeOneGrading D M w) : ⨆ μ, w μ = ⊤ :=
  h.isInternal.submodule_iSup_eq_top

/-- A `U_k`-submodule `N` of a type-1 module whose underlying subspace is graded is a type-1
module, graded by the `N ∩ M_μ`. -/
theorem submodule (h : IsTypeOneGrading D M w)
    (N : Submodule (IntegralFormBaseChange D k) M)
    (hN : IsGradedSubmodule w (N.restrictScalars k)) :
    IsTypeOneGrading D N fun μ => (w μ).comap (N.subtype.restrictScalars k) where
  toWeightLaws := by exact (h.toWeightLaws.comap (M' := N) N.subtype N.injective_subtype :)
  isInternal := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨h.iSupIndep.comap_subtype, iSup_comap_subtype_eq_top hN⟩

/-- The quotient of a type-1 module by a `U_k`-submodule whose underlying subspace is graded is
a type-1 module, graded by the images of the `M_μ`. -/
theorem quotient (h : IsTypeOneGrading D M w)
    (N : Submodule (IntegralFormBaseChange D k) M)
    (hN : IsGradedSubmodule w (N.restrictScalars k)) :
    IsTypeOneGrading D (M ⧸ N) fun μ => (w μ).map (N.mkQ.restrictScalars k) where
  toWeightLaws := h.toWeightLaws.map N.mkQ
  isInternal := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨h.iSupIndep.map_of_ker_inf_iSup_le _ (inf_le_left.trans (by
        rwa [LinearMap.ker_restrictScalars, Submodule.ker_mkQ])), by
      rw [← Submodule.map_iSup, h.iSup_eq_top, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr N.mkQ_surjective⟩

/-- The product of two type-1 modules is a type-1 module, graded by the products `M_μ × M'_μ`. -/
theorem prod (h : IsTypeOneGrading D M w) {w' : X → Submodule k M'}
    (h' : IsTypeOneGrading D M' w') :
    IsTypeOneGrading D (M × M') fun μ => (w μ).prod (w' μ) where
  toWeightLaws := h.toWeightLaws.prod h'.toWeightLaws
  isInternal := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨h.iSupIndep.prod h'.iSupIndep, by
      rw [iSup_prod_submodule, h.iSup_eq_top, h'.iSup_eq_top, Submodule.prod_top]⟩

/-- The kernel of a graded map of type-1 modules is graded. -/
theorem isGradedSubmodule_ker (h : IsTypeOneGrading D M w) {w' : X → Submodule k M'}
    (h' : IsTypeOneGrading D M' w') (g : M →ₗ[IntegralFormBaseChange D k] M')
    (hg : ∀ μ, ∀ m ∈ w μ, g m ∈ w' μ) :
    IsGradedSubmodule w ((LinearMap.ker g).restrictScalars k) := by
  exact QuantizedEnvelopingAlgebra.isGradedSubmodule_ker h.iSup_eq_top h'.iSupIndep
      (g.restrictScalars k) hg

/-- The image of a graded map of type-1 modules is graded. -/
theorem isGradedSubmodule_range (h : IsTypeOneGrading D M w) {w' : X → Submodule k M'}
    (g : M →ₗ[IntegralFormBaseChange D k] M') (hg : ∀ μ, ∀ m ∈ w μ, g m ∈ w' μ) :
    IsGradedSubmodule w' ((LinearMap.range g).restrictScalars k) := by
  simpa [LinearMap.range_restrictScalars] using
    QuantizedEnvelopingAlgebra.isGradedSubmodule_range h.iSup_eq_top (g.restrictScalars k) hg

end IsTypeOneGrading

end Specialization

end QuantizedEnvelopingAlgebra

end TauCeti
