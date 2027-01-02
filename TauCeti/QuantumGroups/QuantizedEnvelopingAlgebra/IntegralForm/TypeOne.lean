/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Prod
public import TauCeti.Algebra.Module.GradedModule.Quotient
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization
import TauCeti.Algebra.Group.Action.Pow

/-!
# Type-1 modules over the specialized integral form

Let `U_k = k ⊗_A U_A` be the specialized integral form (`IntegralFormBaseChange D k`), for a field
`k` with an `A = ℤ[v, v⁻¹]`-algebra structure sending `v` to `q = laurentParameter k ∈ kˣ`. The
parameter `q` is arbitrary: it may be a root of unity of any order, and `k` may have any
characteristic. The `k`-structure on a `U_k`-module is required to be the restriction of the
`U_k`-structure (`IsScalarTower k U_k M`, a parameter of `SatisfiesWeightLaws`).

Let `M` be a `U_k`-module with a given internal grading `G : InternalGrading k M X` by `k`-subspaces
`M_μ = G.piece μ`. The grading satisfies the *weight laws* (`SatisfiesWeightLaws D M G.piece`), and
`M` is said to be type-1 for the grading `G`, when for `m ∈ M_μ`
* `K_y m = q^⟨μ, y⟩ m` for every `y ∈ Y`;
* `[K_y; c choose n] m = [⟨μ, y⟩ + c choose n]_q m` for every `y ∈ Y` and `c ∈ ℤ`, the signed
  Gaussian binomial `signedLaurentQuantumBinomial` specialized at `q`;
* `[Kᵢ; 0 choose n] m = [⟨μ, hᵢ⟩ choose n]_(qᵢ) m`, the signed Gaussian binomial at `qᵢ = q^(dᵢ)`;
* `Eᵢ^(r) M_μ ⊆ M_(μ + rαᵢ)` and `Fᵢ^(r) M_μ ⊆ M_(μ - rαᵢ)`.
These are the images in `U_k` of the generators of `U_A`, so the laws pin down the action of the
torus of `U_k` on each `M_μ` and the weight shifts of its divided powers.

A `U_k`-module `M` is *type-1* (`IsTypeOne D k M`) when some grading of `M` satisfies the weight
laws. Such a grading is unique (`SatisfiesWeightLaws.unique`, in `TypeOne/Graded.lean`), so being
type-1 is a property of the module and not an additional structure.

Graded maps are the degree-zero `LinearMap.IsHomogeneous` maps, and their kernels and
images are homogeneous (`LinearMap.IsHomogeneous.isHomogeneous_ker`,
`LinearMap.IsHomogeneous.isHomogeneous_range`).

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws`: the weight laws for a family of
  subspaces.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne`: a `U_k`-module has a grading satisfying the weight
  laws.

## Main results

* `SatisfiesWeightLaws.k_pow_smul`, `SatisfiesWeightLaws.k_pow_smul_mem`: the powers of `K_y` act on
  `M_μ` by the powers of `q^⟨μ, y⟩`, and so preserve it.
* `SatisfiesWeightLaws.submodule`, `SatisfiesWeightLaws.quotient`, `SatisfiesWeightLaws.prod`:
  the weight laws pass to homogeneous `U_k`-submodules, to quotients by homogeneous
  `U_k`-submodules and to products of two modules, with the gradings `InternalGrading.submodule`,
  `InternalGrading.quotient` and `InternalGrading.prod`.
* `IsTypeOne.of_linearEquiv`, `IsTypeOne.of_subsingleton`, `IsTypeOne.prod`: being type-1 is
  invariant under `U_k`-linear equivalences, and holds for zero modules and products.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapters 3 and 31.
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

/-- `K_y^n` acts on `M_μ` by the scalar `(q^⟨μ, y⟩)^n`. -/
theorem SatisfiesWeightLaws.k_pow_smul {w : X → Submodule k M} (h : SatisfiesWeightLaws D M w)
    {μ : X} {m : M} (hm : m ∈ w μ) (y : Y) (n : ℕ) :
    specializedK D k y ^ n • m = (laurentParameter k ^ D.pairing μ y) ^ n • m :=
  pow_smul_eq_of_smul_eq (h.k_smul hm y) n

/-- The powers of `K_y` preserve each `M_μ`. -/
theorem SatisfiesWeightLaws.k_pow_smul_mem {w : X → Submodule k M} (h : SatisfiesWeightLaws D M w)
    {μ : X} {m : M} (hm : m ∈ w μ) (y : Y) (n : ℕ) : specializedK D k y ^ n • m ∈ w μ := by
  rw [h.k_pow_smul hm]
  exact (w μ).smul_mem _ hm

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

variable [DecidableEq X]

/-- The weight laws pass to products: if `M` and `M'` are type-1 for the gradings `G` and `H`,
then `M × M'` is type-1 for the product grading `G.prod H`. -/
theorem SatisfiesWeightLaws.prod {G : InternalGrading k M X} {H : InternalGrading k M' X}
    (h : SatisfiesWeightLaws D M G.piece) (h' : SatisfiesWeightLaws D M' H.piece) :
    SatisfiesWeightLaws D (M × M') (G.prod H).piece := by
  rw [funext (InternalGrading.prod_piece G H)]
  exact
    { k_smul := fun hm y => Prod.ext (h.k_smul hm.1 y) (h'.k_smul hm.2 y)
      toralBinomial_smul := fun hm y c n =>
        Prod.ext (h.toralBinomial_smul hm.1 y c n) (h'.toralBinomial_smul hm.2 y c n)
      simpleToralBinomial_smul := fun hm i n =>
        Prod.ext (h.simpleToralBinomial_smul hm.1 i n) (h'.simpleToralBinomial_smul hm.2 i n)
      dividedE_smul_mem := fun hm i r =>
        ⟨h.dividedE_smul_mem hm.1 i r, h'.dividedE_smul_mem hm.2 i r⟩
      dividedF_smul_mem := fun hm i r =>
        ⟨h.dividedF_smul_mem hm.1 i r, h'.dividedF_smul_mem hm.2 i r⟩ }

/-- A homogeneous `U_k`-submodule `N` of a type-1 module is type-1, for the grading
`G.submodule N hN` by the `N ∩ M_μ`. -/
theorem SatisfiesWeightLaws.submodule {G : InternalGrading k M X}
    (h : SatisfiesWeightLaws D M G.piece) (N : Submodule (IntegralFormBaseChange D k) M)
    (hN : DirectSum.SetLike.IsHomogeneous G.piece N) :
    SatisfiesWeightLaws D N (G.submodule N hN).piece := by
  rw [funext (InternalGrading.submodule_piece G N hN)]
  exact h.comap (M' := N) N.subtype N.injective_subtype

/-- The quotient of a type-1 module by a homogeneous `U_k`-submodule `N` is type-1, for the
grading `G.quotient N hN` by the images of the `M_μ`. -/
theorem SatisfiesWeightLaws.quotient {G : InternalGrading k M X}
    (h : SatisfiesWeightLaws D M G.piece) (N : Submodule (IntegralFormBaseChange D k) M)
    (hN : DirectSum.SetLike.IsHomogeneous G.piece N) :
    SatisfiesWeightLaws D (M ⧸ N) (G.quotient N hN).piece := by
  rw [funext (InternalGrading.quotient_piece G N hN)]
  exact h.map N.mkQ

/-! ### Type-1 modules -/

variable (D k M) in
/-- A `U_k`-module is type-1 if it has a grading by `X` satisfying the weight laws. -/
def IsTypeOne : Prop :=
  ∃ G : InternalGrading k M X, SatisfiesWeightLaws D M G.piece

/-- A module is type-1 exactly when it has a grading satisfying the weight laws. -/
theorem isTypeOne_iff :
    IsTypeOne D k M ↔ ∃ G : InternalGrading k M X, SatisfiesWeightLaws D M G.piece :=
  Iff.rfl

/-- A module with a grading satisfying the weight laws is type-1. -/
theorem SatisfiesWeightLaws.isTypeOne {G : InternalGrading k M X}
    (h : SatisfiesWeightLaws D M G.piece) : IsTypeOne D k M :=
  ⟨G, h⟩

/-- Being type-1 is invariant under `U_k`-linear equivalences. -/
theorem IsTypeOne.of_linearEquiv (h : IsTypeOne D k M)
    (e : M ≃ₗ[IntegralFormBaseChange D k] M') : IsTypeOne D k M' := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G.map (e.restrictScalars k), ?_⟩
  rw [funext (InternalGrading.map_piece G (e.restrictScalars k))]
  exact hG.map e.toLinearMap

/-- A zero module is type-1. -/
theorem IsTypeOne.of_subsingleton [Subsingleton M] : IsTypeOne D k M := by
  have hG : DirectSum.IsInternal fun _ : X => (⊥ : Submodule k M) :=
    ⟨Function.injective_of_subsingleton _, fun x => ⟨0, Subsingleton.elim _ x⟩⟩
  refine ⟨⟨_, hG⟩, ?_⟩
  constructor
  · exact fun _ _ => Subsingleton.elim _ _
  · exact fun _ _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ _ => (Submodule.mem_bot k).mpr (Subsingleton.elim _ _)
  · exact fun _ _ _ => (Submodule.mem_bot k).mpr (Subsingleton.elim _ _)

/-- The product of two type-1 modules is type-1. -/
theorem IsTypeOne.prod (hM : IsTypeOne D k M) (hM' : IsTypeOne D k M') :
    IsTypeOne D k (M × M') := by
  obtain ⟨G, hG⟩ := hM
  obtain ⟨H, hH⟩ := hM'
  exact ⟨_, hG.prod hH⟩

end QuantizedEnvelopingAlgebra

end TauCeti
