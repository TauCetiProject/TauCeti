/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.GaussianElimination
public import TauCeti.Algebra.Homology.ModuleCat.FinsuppChainComplex

/-!
# Graded contractions as homotopy equivalences of chain complexes

A graded free differential module `(ι →₀ R, d)`, whose differential lowers the degree of the
generators by one, is a chain complex (`LinearMap.finsuppChainComplex`). A contraction whose
inclusion and projection preserve degrees and whose homotopy raises degrees by one is then a
homotopy equivalence of chain complexes
(`TauCeti.LinearContraction.finsuppChainComplexHomotopyEquiv`), with the projection as its chain
map and the inclusion as its homotopy inverse.

In particular, Gaussian elimination of a pair of distinct generators `x, y` joined by a unit
coefficient, which forces `deg x = deg y + 1` over a nontrivial ring, is a homotopy equivalence of
chain complexes (`LinearMap.gaussianEliminationHomotopyEquiv`), so it preserves homology in each
degree, and not only the total homology computed by `TauCeti.LinearContraction.homologyEquiv`. This
is the graded form of the algebraic model of a birth or death of a pair of critical points.

## Main definitions

* `TauCeti.LinearContraction.finsuppChainComplexHomotopyEquiv`: the homotopy equivalence of a
  graded contraction.
* `LinearMap.gaussianEliminationHomotopyEquiv`: the homotopy equivalence of Gaussian elimination.

## Main results

* `LinearMap.deg_eq_of_gaussianEliminationContraction_incl_single_apply_ne_zero`: the inclusion of
  Gaussian elimination preserves the degree.

## References

* D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications 16 (2007),
  Lemma 4.2 (Gaussian elimination).
-/

public section

open CategoryTheory Finsupp

universe u v w

/-! ### Graded contractions -/

namespace TauCeti.LinearContraction

open LinearMap

variable {R : Type u} {ι κ : Type v} {A : Type w} [Ring R] [AddRightCancelSemigroup A] [One A]
  {dι : Module.End R (ι →₀ R)} {dκ : Module.End R (κ →₀ R)} {degι : ι → A} {degκ : κ → A}
  {hdι : ∀ i j a, dι (Finsupp.single i a) j ≠ 0 → degι i = degι j + 1} {hdι' : dι ∘ₗ dι = 0}
  {hdκ : ∀ i j a, dκ (Finsupp.single i a) j ≠ 0 → degκ i = degκ j + 1} {hdκ' : dκ ∘ₗ dκ = 0}

variable (hdι hdι' hdκ hdκ') in
/-- **A graded contraction is a homotopy equivalence of chain complexes.** If the inclusion and
the projection of a contraction of `(ι →₀ R, dι)` onto `(κ →₀ R, dκ)` preserve the degrees of the
generators and its homotopy raises them by one, then the projection is a homotopy equivalence from
the chain complex of `dι` to that of `dκ`, with homotopy inverse the inclusion. -/
noncomputable def finsuppChainComplexHomotopyEquiv (c : LinearContraction dι dκ)
    (hincl : ∀ i j a, c.incl (Finsupp.single i a) j ≠ 0 → degι j = degκ i)
    (hproj : ∀ i j a, c.proj (Finsupp.single i a) j ≠ 0 → degκ j = degι i)
    (hhomotopy : ∀ i j a, c.homotopy (Finsupp.single i a) j ≠ 0 → degι j = degι i + 1) :
    HomotopyEquiv (finsuppChainComplex dι degι hdι hdι')
      (finsuppChainComplex dκ degκ hdκ hdκ') where
  hom := finsuppChainComplexHom hdι hdι' hdκ hdκ' c.proj hproj c.proj_comp_dM.symm
  inv := finsuppChainComplexHom hdκ hdκ' hdι hdι' c.incl hincl c.dM_comp_incl
  homotopyHomInvId :=
    (finsuppChainComplexHomotopy (φ := LinearMap.id) (ψ := c.incl ∘ₗ c.proj)
      (fun n ↦ by
        rw [HomologicalComplex.id_f, finsuppComponent_id]
        exact ModuleCat.ofHom_id.symm)
      (fun n ↦ by
        rw [HomologicalComplex.comp_f, finsuppChainComplexHom_f, finsuppChainComplexHom_f]
        exact (ModuleCat.ofHom_comp _ _).symm.trans <| congrArg ModuleCat.ofHom <|
          (finsuppComponent_comp c.proj c.incl n fun i j a hi h ↦ (hproj i j a h).trans hi).symm)
      c.homotopy hhomotopy
      (by rw [c.dM_comp_homotopy_add_homotopy_comp_dM]; abel)).symm
  homotopyInvHomId := Homotopy.ofEq <| HomologicalComplex.hom_ext _ _ fun n ↦ by
    rw [HomologicalComplex.comp_f, finsuppChainComplexHom_f, finsuppChainComplexHom_f,
      HomologicalComplex.id_f]
    refine (ModuleCat.ofHom_comp _ _).symm.trans <| (congrArg ModuleCat.ofHom ?_).trans
      ModuleCat.ofHom_id
    rw [← finsuppComponent_comp c.incl c.proj n fun i j a hi h ↦ (hincl i j a h).trans hi,
      c.proj_comp_incl, finsuppComponent_id]

/-- The chain map of the homotopy equivalence of a graded contraction is induced by its
projection. -/
@[simp]
theorem finsuppChainComplexHomotopyEquiv_hom (c : LinearContraction dι dκ)
    (hincl : ∀ i j a, c.incl (Finsupp.single i a) j ≠ 0 → degι j = degκ i)
    (hproj : ∀ i j a, c.proj (Finsupp.single i a) j ≠ 0 → degκ j = degι i)
    (hhomotopy : ∀ i j a, c.homotopy (Finsupp.single i a) j ≠ 0 → degι j = degι i + 1) :
    (c.finsuppChainComplexHomotopyEquiv hdι hdι' hdκ hdκ' hincl hproj hhomotopy).hom =
      finsuppChainComplexHom hdι hdι' hdκ hdκ' c.proj hproj c.proj_comp_dM.symm :=
  (rfl)

/-- The homotopy inverse of the homotopy equivalence of a graded contraction is induced by its
inclusion. -/
@[simp]
theorem finsuppChainComplexHomotopyEquiv_inv (c : LinearContraction dι dκ)
    (hincl : ∀ i j a, c.incl (Finsupp.single i a) j ≠ 0 → degι j = degκ i)
    (hproj : ∀ i j a, c.proj (Finsupp.single i a) j ≠ 0 → degκ j = degι i)
    (hhomotopy : ∀ i j a, c.homotopy (Finsupp.single i a) j ≠ 0 → degι j = degι i + 1) :
    (c.finsuppChainComplexHomotopyEquiv hdι hdι' hdκ hdκ' hincl hproj hhomotopy).inv =
      finsuppChainComplexHom hdκ hdκ' hdι hdι' c.incl hincl c.dM_comp_incl :=
  (rfl)

end TauCeti.LinearContraction

/-! ### Gaussian elimination -/

namespace LinearMap

variable {R : Type u} {ι : Type v} {A : Type w} [Ring R] [AddRightCancelSemigroup A] [One A]
  {d : Module.End R (ι →₀ R)} {deg : ι → A} {x y : ι}

variable (hdeg : ∀ i j a, d (Finsupp.single i a) j ≠ 0 → deg i = deg j + 1) (hd : d ∘ₗ d = 0)
  (hne : x ≠ y) (hu : IsUnit (d (Finsupp.single x 1) y))

include hdeg hu in
/-- Over a nontrivial ring, the unit coefficient `⟨d x, y⟩` forces `deg x = deg y + 1`. -/
private theorem deg_eq_add_one_of_isUnit [Nontrivial R] : deg x = deg y + 1 :=
  hdeg x y 1 hu.ne_zero

include hdeg hne in
/-- **The inclusion of Gaussian elimination preserves the degree.** If `d` lowers the degree of the
generators by one, a generator `j` with a nonzero coefficient in the image of a generator `i` under
the inclusion of Gaussian elimination has the degree of `i`. -/
theorem deg_eq_of_gaussianEliminationContraction_incl_single_apply_ne_zero
    {i : ({x, y}ᶜ : Set ι)} {j : ι} {a : R}
    (h : (d.gaussianEliminationContraction x y hd hne hu).incl
      (Finsupp.single i a) j ≠ 0) : deg j = deg i := by
  simp only [gaussianEliminationContraction_incl_apply, mapDomain_single, smul_single, smul_eq_mul,
    mul_one, sub_apply] at h
  by_cases hij : (i : ι) = j
  · rw [hij]
  simp only [single_eq_of_ne' hij, zero_sub, neg_ne_zero] at h
  have : Nontrivial R := ⟨⟨_, 0, h⟩⟩
  obtain ⟨rfl, h⟩ := single_apply_ne_zero.1 h
  rw [deg_eq_add_one_of_isUnit hdeg hu, hdeg _ _ _ (left_ne_zero_of_mul h)]

include hdeg hne in
private theorem gaussianEliminationContraction_proj_degree {i : ι} {j : ({x, y}ᶜ : Set ι)} {a : R}
    (h : (d.gaussianEliminationContraction x y hd hne hu).proj
      (Finsupp.single i a) j ≠ 0) : deg j = deg i := by
  simp only [gaussianEliminationContraction_proj_apply, sub_apply, subtypeDomain_apply, smul_apply,
    smul_eq_mul] at h
  by_cases hij : i = j
  · rw [hij]
  simp only [single_eq_of_ne' hij, zero_sub, neg_ne_zero] at h
  have : Nontrivial R := ⟨⟨_, 0, h⟩⟩
  obtain ⟨rfl, -⟩ := single_apply_ne_zero.1 (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  exact add_right_cancel ((hdeg _ _ _ (right_ne_zero_of_mul h)).symm.trans
    (deg_eq_add_one_of_isUnit hdeg hu))

include hdeg in
private theorem gaussianEliminationContraction_homotopy_degree {i j : ι} {a : R}
    (h : (d.gaussianEliminationContraction x y hd hne hu).homotopy
      (Finsupp.single i a) j ≠ 0) : deg j = deg i + 1 := by
  simp only [gaussianEliminationContraction_homotopy, gaussianEliminationHomotopy_apply,
    smul_single, smul_eq_mul, mul_one] at h
  have : Nontrivial R := ⟨⟨_, 0, h⟩⟩
  obtain ⟨rfl, h⟩ := single_apply_ne_zero.1 h
  obtain ⟨rfl, -⟩ := single_apply_ne_zero.1 (left_ne_zero_of_mul h)
  exact deg_eq_add_one_of_isUnit hdeg hu

variable (d x y) in
/-- **Gaussian elimination is a homotopy equivalence of chain complexes.** If `d` squares to zero
and lowers the degree of the generators by one, and `x ≠ y` are generators joined by a unit
coefficient `⟨d x, y⟩` (which forces `deg x = deg y + 1` over a nontrivial ring), then the chain
complex of `d` is homotopy equivalent to the chain complex of the reduced differential on the
remaining generators, by the projection of Gaussian elimination. In particular their homologies
agree in each degree. -/
noncomputable def gaussianEliminationHomotopyEquiv :
    HomotopyEquiv (finsuppChainComplex d deg hdeg hd)
      (finsuppChainComplex (d.gaussianElimination x y) (fun i ↦ deg i)
        (fun _ _ _ h ↦ eq_add_of_gaussianElimination_single_apply_ne_zero hdeg
          (haveI : Nontrivial R := ⟨⟨_, 0, h⟩⟩; hu.ne_zero) h)
        (gaussianElimination_comp_self hd hne hu)) :=
  (d.gaussianEliminationContraction x y hd hne hu).toLinearContraction
    |>.finsuppChainComplexHomotopyEquiv _ _ _ _
      (fun _ _ _ ↦
        deg_eq_of_gaussianEliminationContraction_incl_single_apply_ne_zero hdeg hd hne hu)
      (fun _ _ _ ↦ gaussianEliminationContraction_proj_degree hdeg hd hne hu)
      (fun _ _ _ ↦ gaussianEliminationContraction_homotopy_degree hdeg hd hne hu)

variable (d x y) in
/-- The homotopy equivalence of Gaussian elimination is the projection of Gaussian elimination in
each degree. -/
@[simp]
theorem gaussianEliminationHomotopyEquiv_hom_f (n : A) :
    (d.gaussianEliminationHomotopyEquiv x y hdeg hd hne hu).hom.f n =
      ModuleCat.ofHom (finsuppComponent deg (fun i : ({x, y}ᶜ : Set ι) ↦ deg i)
        (d.gaussianEliminationContraction x y hd hne hu).proj n n) := by
  rw [gaussianEliminationHomotopyEquiv,
    TauCeti.LinearContraction.finsuppChainComplexHomotopyEquiv_hom, finsuppChainComplexHom_f]

variable (d x y) in
/-- The homotopy inverse of the homotopy equivalence of Gaussian elimination is the inclusion of
Gaussian elimination in each degree. -/
@[simp]
theorem gaussianEliminationHomotopyEquiv_inv_f (n : A) :
    (d.gaussianEliminationHomotopyEquiv x y hdeg hd hne hu).inv.f n =
      ModuleCat.ofHom (finsuppComponent (fun i : ({x, y}ᶜ : Set ι) ↦ deg i) deg
        (d.gaussianEliminationContraction x y hd hne hu).incl n n) := by
  rw [gaussianEliminationHomotopyEquiv,
    TauCeti.LinearContraction.finsuppChainComplexHomotopyEquiv_inv, finsuppChainComplexHom_f]

end LinearMap
