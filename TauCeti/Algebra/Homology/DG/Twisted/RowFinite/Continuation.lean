/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Filtration
public import TauCeti.Algebra.Homology.DG.Twisted.Continuation
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Continuation maps for row-finite twisted modules

A continuation cocycle between row-finite twisting cocycles specifies a finite row for each
source generator. Its equation says that the differential of this row is the image of the
source differential row. The DG Leibniz rule extends this generator equation to a chain map
on the entire free left module. No finiteness assumption on either generator set is needed. In
the same way the rows pull solutions of the cocycle equation in a DG left module back along the
cocycle (`TauCeti.RowFiniteContinuationCocycle.linearCombination_linearCombination_ν`).
A composite of chain maps of degree zero from one free module to another through a DG left module
gives a continuation cocycle (`TauCeti.RowFiniteContinuationCocycle.ofLinearMap`).

Composition substitutes finite rows into finite rows, so it again has finite rows. A map of
generators preserving the indices and the rows gives the continuation cocycle sending each
generator to its image (`TauCeti.RowFiniteContinuationCocycle.ofMapDomain`), which relabels
vectors. Tensoring
with a DG right module gives continuation maps on finite-support coefficient vectors. These
maps preserve total degree and commute with the twisted coefficient differentials. This is
ordinary tensor functoriality, not a claim that the twisted modules are resolutions. When no
entry of the cocycle strictly increases the index, the coefficient map preserves the index
filtration (`TauCeti.RowFiniteContinuationCocycle.coefficientMap_mem_rowFiniteIndexFiltration`).
More generally, when the rows at the generators of a set `s` are carried by a set `t`, it sends the
coefficient vectors carried by `s` to vectors carried by `t`
(`TauCeti.RowFiniteContinuationCocycle.coefficientMap_mem_supported`).

The generator equation uses `rowFiniteTwistedDifferential`, which includes the Koszul signs.
The theorem `RowFiniteContinuationCocycle.continuation_iff` expands it into the usual signed
continuation equation. For finite bases, the induced coefficient map is the existing
`continuationMap` through the finite-support/function equivalence.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 1.4, Definition 1.10.
* B. Keller, *Deriving DG categories*, Section 6.1.
-/

public noncomputable section

open DirectSum MulOpposite

namespace TauCeti

universe uR uA uM uN uP uQ uS uT

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  {P : Type uP} {Q : Type uQ} {S : Type uS} {T : Type uT}
  {indP : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ} {indT : T → ℤ}

/-- A row-finite continuation cocycle. The continuation equation is imposed only on generators;
the chain-map identity on all vectors follows from the DG Leibniz rule. -/
structure RowFiniteContinuationCocycle
    (mP : RowFiniteTwistingCocycle 𝒜 d P indP)
    (mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ) where
  /-- The finite row which is the image of each source generator. -/
  ν : P → Q →₀ A
  /-- A matrix entry has the degree of a degree-zero map between the shifted generators. -/
  mem_graded : ∀ x y, ν x y ∈ 𝒜 (indQ y - indP x)
  /-- The differential of an image row is the image of the source differential row. -/
  continuation : ∀ x, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m (ν x) =
    Finsupp.linearCombination A ν (mP.m x)

namespace RowFiniteContinuationCocycle

variable {mP : RowFiniteTwistingCocycle 𝒜 d P indP}
  {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}
  {mS : RowFiniteTwistingCocycle 𝒜 d S indS}
  {mT : RowFiniteTwistingCocycle 𝒜 d T indT}

@[ext]
theorem ext {ν μ : RowFiniteContinuationCocycle mP mQ}
    (h : ∀ x y, ν.ν x y = μ.ν x y) : ν = μ := by
  cases ν
  cases μ
  congr
  funext x
  exact Finsupp.ext (h x)

/-- Expansion of the generator equation into the signed finite-row continuation equation.
The second sum has the source convention's sign `(-1)^(indP x - indQ y - 1)`. -/
theorem continuation_iff (ν : P → Q →₀ A)
    (hν : ∀ x y, ν x y ∈ 𝒜 (indQ y - indP x)) (x : P) :
    rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m (ν x) =
        Finsupp.linearCombination A ν (mP.m x) ↔
      Finsupp.mapRange.linearMap d (ν x) =
        Finsupp.linearCombination A ν (mP.m x) +
          (ν x).sum (fun y a ↦ (indP x - indQ y - 1).negOnePow • (a • mQ.m y)) := by
  rw [rowFiniteTwistedDifferential_apply_of_mem mQ.m (hν x)]
  simp only [Int.negOnePow_sub_sub_one, Units.neg_smul, Finsupp.sum, Finset.sum_neg_distrib]
  constructor
  · intro heq
    rw [← heq]
    abel
  · intro heq
    rw [heq]
    abel

/-- A continuation cocycle from images `g x` of the generators of total degree `-indP x`, the
degrees of a degree-zero map, satisfying the generator equation. -/
def ofTotalGrading (g : P → Q →₀ A) (hg : ∀ x, g x ∈ rowFiniteTotalGrading 𝒜 indQ (-indP x))
    (hgd : ∀ x, Finsupp.linearCombination A g (mP.m x) =
      rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m (g x)) :
    RowFiniteContinuationCocycle mP mQ where
  ν := g
  mem_graded x y := by
    simpa only [neg_add_eq_sub] using (mem_rowFiniteTotalGrading_iff _ _).mp (hg x) y
  continuation x := (hgd x).symm

@[simp]
theorem ofTotalGrading_ν (g : P → Q →₀ A)
    (hg : ∀ x, g x ∈ rowFiniteTotalGrading 𝒜 indQ (-indP x))
    (hgd : ∀ x, Finsupp.linearCombination A g (mP.m x) =
      rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m (g x)) :
    (ofTotalGrading g hg hgd).ν = g :=
  (rfl)

section OfLinearMap

variable {N : Type uN} [AddCommGroup N] [Module R N] [Module A N] {𝒩 : ℤ → Submodule R N}
  {dN : N →ₗ[R] N}

/-- **The continuation cocycle of a composite `K_{mP} → N → K_{mQ}`.** The first map is the
`A`-linear extension of `ε : P → N` and the second is an `A`-linear map `s`, and both are chain maps
of degree zero. The rows of the cocycle are `s (ε x)`. -/
def ofLinearMap (s : N →ₗ[A] Q →₀ A)
    (hs : LinearMap.IsHomogeneous s 𝒩 (rowFiniteTotalGrading 𝒜 indQ) 0)
    (hsd : ∀ y, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m (s y) = s (dN y))
    (ε : P → N) (hε : ∀ x, ε x ∈ 𝒩 (-indP x))
    (hεd : ∀ x, Finsupp.linearCombination A ε (mP.m x) = dN (ε x)) :
    RowFiniteContinuationCocycle mP mQ :=
  .ofTotalGrading (s ∘ ε)
    (fun x ↦ by simpa only [add_zero, Function.comp_apply] using hs.map_mem (hε x)) fun x ↦ by
      rw [Function.comp_apply, hsd, ← hεd, Finsupp.apply_linearCombination]

@[simp]
theorem ofLinearMap_ν (s : N →ₗ[A] Q →₀ A)
    (hs : LinearMap.IsHomogeneous s 𝒩 (rowFiniteTotalGrading 𝒜 indQ) 0)
    (hsd : ∀ y, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m (s y) = s (dN y))
    (ε : P → N) (hε : ∀ x, ε x ∈ 𝒩 (-indP x))
    (hεd : ∀ x, Finsupp.linearCombination A ε (mP.m x) = dN (ε x)) :
    (ofLinearMap s hs hsd ε hε hεd).ν = s ∘ ε :=
  ofTotalGrading_ν _ _ _

end OfLinearMap

variable (ν : RowFiniteContinuationCocycle mP mQ)

/-- Over an algebra concentrated in cohomological degrees `≤ 0`, a row-finite continuation cocycle
has no entries strictly increasing the index: `ν x y` has degree `indQ y - indP x`. -/
theorem ν_eq_zero_of_lt_of_nonpos (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) {x : P} {y : Q}
    (hxy : indP x < indQ y) : ν.ν x y = 0 := by
  have hν := ν.mem_graded x y
  rw [h𝒜 _ (by omega)] at hν
  exact (Submodule.mem_bot R).1 hν

/-- The row of a generator `x` has total degree `-indP x`: it is the image of a generator under a
degree-zero map. -/
theorem ν_mem_rowFiniteTotalGrading (x : P) :
    ν.ν x ∈ rowFiniteTotalGrading 𝒜 indQ (-indP x) :=
  (mem_rowFiniteTotalGrading_iff _ _).mpr fun y ↦ by
    simpa only [neg_add_eq_sub] using ν.mem_graded x y

/-- Substitution of finite continuation rows preserves total degree. -/
theorem linearCombination_mem_totalGrading {n : ℤ} {f : P →₀ A}
    (hf : f ∈ rowFiniteTotalGrading 𝒜 indP n) :
    Finsupp.linearCombination A ν.ν f ∈ rowFiniteTotalGrading 𝒜 indQ n :=
  linearCombination_mem_of_mem_rowFiniteTotalGrading ν.ν_mem_rowFiniteTotalGrading hf

/-- The generator equation extends to the entire free left module by the DG Leibniz rule. -/
theorem linearCombination_differential (hA : IsDGAlgebra 𝒜 d) (f : P →₀ A) :
    rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m
        (Finsupp.linearCombination A ν.ν f) =
      Finsupp.linearCombination A ν.ν
        (rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m f) :=
  (linearCombination_rowFiniteTwistedDifferential
    (mQ.isDGLeftModule_rowFiniteTwistedDifferential hA) mP.m
    (fun x ↦ (ν.continuation x).symm) f).symm

section LeftModule

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module A M]
  {ℳ : ℤ → Submodule R M} [SetLike.GradedSMul 𝒜 ℳ]

/-- Combining elements `g y` of a graded left module, of degrees `-indQ y`, with the row of a
generator `x` gives an element of degree `-indP x`. -/
theorem linearCombination_ν_mem {g : Q → M} (hg : ∀ y, g y ∈ ℳ (-indQ y)) (x : P) :
    Finsupp.linearCombination A g (ν.ν x) ∈ ℳ (-indP x) :=
  linearCombination_mem_of_mem_rowFiniteTotalGrading hg (ν.ν_mem_rowFiniteTotalGrading x)

/-- **Continuation cocycles pull solutions of the cocycle equation back**: let `ν` be a continuation
cocycle from `mP` to `mQ`, and `g` a family of elements of a DG left module solving the cocycle
equation `∑_z mQ_{y,z} · g_z = d g_y` of `mQ`. The combinations `x ↦ ∑_y ν_{x,y} · g_y` solve the
cocycle equation of `mP`. -/
theorem linearCombination_linearCombination_ν [IsScalarTower R A M] [DirectSum.Decomposition ℳ]
    {hA : IsDGAlgebra 𝒜 d} {dM : M →ₗ[R] M} (hM : IsDGLeftModule hA ℳ dM) {g : Q → M}
    (hg : ∀ y, Finsupp.linearCombination A g (mQ.m y) = dM (g y)) (x : P) :
    Finsupp.linearCombination A (fun y ↦ Finsupp.linearCombination A g (ν.ν y)) (mP.m x) =
      dM (Finsupp.linearCombination A g (ν.ν x)) := by
  rw [← linearCombination_rowFiniteTwistedDifferential hM mQ.m hg, ν.continuation,
    Finsupp.linearCombination_linearCombination]

end LeftModule

/-- The identity continuation cocycle has one unit entry in each row. -/
def refl (m : RowFiniteTwistingCocycle 𝒜 d P indP) (hA : IsDGAlgebra 𝒜 d) :
    RowFiniteContinuationCocycle m m where
  ν x := Finsupp.single x 1
  mem_graded x y := by
    classical
    by_cases hxy : x = y
    · subst y
      simpa using SetLike.one_mem_graded 𝒜
    · simp [Finsupp.single_eq_of_ne (Ne.symm hxy)]
  continuation x := by
    rw [m.differential_single_one hA]
    simp [Finsupp.linearCombination_apply]

@[simp]
theorem refl_ν (m : RowFiniteTwistingCocycle 𝒜 d P indP) (hA : IsDGAlgebra 𝒜 d) (x : P) :
    (refl m hA).ν x = Finsupp.single x 1 := (rfl)

/-- Composition substitutes the second finite row into each entry of the first finite row. -/
def comp (μ : RowFiniteContinuationCocycle mQ mS) (hA : IsDGAlgebra 𝒜 d) :
    RowFiniteContinuationCocycle mP mS where
  ν x := Finsupp.linearCombination A μ.ν (ν.ν x)
  mem_graded x y := by
    have hmem := μ.linearCombination_mem_totalGrading (ν.ν_mem_rowFiniteTotalGrading x)
    rw [mem_rowFiniteTotalGrading_iff] at hmem
    have := hmem y
    simpa only [neg_add_eq_sub] using this
  continuation x := by
    rw [μ.linearCombination_differential hA, ν.continuation,
      Finsupp.linearCombination_linearCombination]

@[simp]
theorem comp_ν (μ : RowFiniteContinuationCocycle mQ mS) (hA : IsDGAlgebra 𝒜 d) (x : P) :
    (ν.comp μ hA).ν x = Finsupp.linearCombination A μ.ν (ν.ν x) := (rfl)

@[simp]
theorem refl_comp (hA : IsDGAlgebra 𝒜 d) : (refl mP hA).comp ν hA = ν := by
  ext x y
  simp

@[simp]
theorem comp_refl (hA : IsDGAlgebra 𝒜 d) : ν.comp (refl mQ hA) hA = ν := by
  ext x y
  simp [Finsupp.linearCombination_apply]

/-- Composition of row-finite continuation cocycles is associative. -/
theorem comp_assoc (μ : RowFiniteContinuationCocycle mQ mS)
    (κ : RowFiniteContinuationCocycle mS mT) (hA : IsDGAlgebra 𝒜 d) :
    (ν.comp μ hA).comp κ hA = ν.comp (μ.comp κ hA) hA := by
  ext x y
  simp only [comp_ν, Finsupp.linearCombination_linearCombination]
  -- The composed rows occur as an unapplied function argument to linearCombination,
  -- so the pointwise comp_ν rewrite needs function extensionality here.
  rw [show (μ.comp κ hA).ν = fun z ↦ Finsupp.linearCombination A κ.ν (μ.ν z) from
    funext fun z ↦ comp_ν μ κ hA z]

/-- **The continuation cocycle of a relabelling of generators.** If `e : P → Q` preserves the
indices and carries the row of each `x` to the row of `e x`, sending each generator `x` to the
generator `e x` is a continuation cocycle. On vectors it is the relabelling `Finsupp.mapDomain e`
(`TauCeti.RowFiniteContinuationCocycle.linearCombination_ofMapDomain_ν`). -/
def ofMapDomain (e : P → Q) (hind : ∀ x, indQ (e x) = indP x)
    (hm : ∀ x, mQ.m (e x) = Finsupp.mapDomain e (mP.m x)) (hA : IsDGAlgebra 𝒜 d) :
    RowFiniteContinuationCocycle mP mQ where
  ν x := Finsupp.single (e x) 1
  mem_graded x y := by
    classical
    by_cases hxy : e x = y
    · subst y
      simpa [hind] using SetLike.one_mem_graded 𝒜
    · simp [Finsupp.single_eq_of_ne (Ne.symm hxy)]
  continuation x := by
    rw [mQ.differential_single_one hA, hm, Finsupp.linearCombination_single_one_eq_mapDomain]

@[simp]
theorem ofMapDomain_ν (e : P → Q) (hind : ∀ x, indQ (e x) = indP x)
    (hm : ∀ x, mQ.m (e x) = Finsupp.mapDomain e (mP.m x)) (hA : IsDGAlgebra 𝒜 d) (x : P) :
    (ofMapDomain e hind hm hA).ν x = Finsupp.single (e x) 1 :=
  (rfl)

/-- The continuation cocycle of a relabelling acts on vectors by relabelling them. -/
@[simp]
theorem linearCombination_ofMapDomain_ν (e : P → Q) (hind : ∀ x, indQ (e x) = indP x)
    (hm : ∀ x, mQ.m (e x) = Finsupp.mapDomain e (mP.m x)) (hA : IsDGAlgebra 𝒜 d) (f : P →₀ A) :
    Finsupp.linearCombination A (ofMapDomain e hind hm hA).ν f = Finsupp.mapDomain e f :=
  Finsupp.linearCombination_single_one_eq_mapDomain e f

/-- The relabelling along the identity is the identity continuation cocycle. -/
@[simp]
theorem ofMapDomain_id (hind : ∀ x, indP (id x) = indP x)
    (hm : ∀ x, mP.m (id x) = Finsupp.mapDomain id (mP.m x)) (hA : IsDGAlgebra 𝒜 d) :
    ofMapDomain id hind hm hA = refl mP hA := by
  ext x y
  simp

/-- The composite of two relabellings is the relabelling along the composite map. -/
@[simp]
theorem ofMapDomain_comp (e : P → Q) (hind : ∀ x, indQ (e x) = indP x)
    (hm : ∀ x, mQ.m (e x) = Finsupp.mapDomain e (mP.m x)) (e' : Q → S)
    (hind' : ∀ y, indS (e' y) = indQ y) (hm' : ∀ y, mS.m (e' y) = Finsupp.mapDomain e' (mQ.m y))
    (hA : IsDGAlgebra 𝒜 d) :
    (ofMapDomain e hind hm hA).comp (ofMapDomain e' hind' hm' hA) hA =
      ofMapDomain (e' ∘ e) (fun x ↦ (hind' (e x)).trans (hind x))
        (fun x ↦ by rw [Function.comp_apply, hm', hm, ← Finsupp.mapDomain_comp]) hA := by
  ext x y
  simp

section Coefficients

open BalancedTensorProduct

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]

/-- Tensor the finite-row substitution map with the identity on right coefficients. -/
def tensorMap : BalancedTensorProduct R A M (P →₀ A) →ₗ[R]
    BalancedTensorProduct R A M (Q →₀ A) :=
  BalancedTensorProduct.map LinearMap.id ((Finsupp.linearCombination A ν.ν).restrictScalars R)
    (fun _ _ ↦ rfl) (fun a f ↦ by simp only [LinearMap.restrictScalars_apply, map_smul])

/-- On pure tensors, row substitution leaves the right coefficient unchanged. -/
@[simp]
theorem tensorMap_tmul (α : M) (g : P →₀ A) :
    ν.tensorMap (tmul R A α g) =
      tmul R A α (Finsupp.linearCombination A ν.ν g) := by
  exact BalancedTensorProduct.map_tmul ..

variable [IsScalarTower R Aᵐᵒᵖ M]

/-- Continuation on coefficient vectors, obtained by tensoring the free left-module map. -/
def coefficientMap : (P →₀ M) →ₗ[R] (Q →₀ M) :=
  (finsuppScalarRight R A M Q).toLinearMap ∘ₗ ν.tensorMap ∘ₗ
    (finsuppScalarRight R A M P).symm.toLinearMap

/-- The coefficient map is the tensor map under the free-module tensor identification. -/
@[simp]
theorem coefficientMap_finsuppScalarRight (z : BalancedTensorProduct R A M (P →₀ A)) :
    ν.coefficientMap (finsuppScalarRight R A M P z) =
      finsuppScalarRight R A M Q (ν.tensorMap z) := by
  simp [coefficientMap]

/-- On pure tensors, continuation applies row substitution only to the free left factor. -/
theorem coefficientMap_tmul (α : M) (g : P →₀ A) :
    ν.coefficientMap (finsuppScalarRight R A M P (tmul R A α g)) =
      finsuppScalarRight R A M Q (tmul R A α (Finsupp.linearCombination A ν.ν g)) := by
  rw [coefficientMap_finsuppScalarRight, tensorMap_tmul]

/-- The image of an elementary coefficient vector has precisely the specified finite row. -/
theorem coefficientMap_single (x : P) (α : M) :
    ν.coefficientMap (Finsupp.single x α) =
      (ν.ν x).sum (fun y a ↦ Finsupp.single y (op a • α)) := by
  rw [single_eq_finsuppScalarRight_tmul R A M P x α, coefficientMap_tmul]
  simp [finsuppScalarRight_tmul]

/-- The entry formula for an elementary coefficient vector, with no Koszul sign. -/
@[simp]
theorem coefficientMap_single_apply (x : P) (α : M) (y : Q) :
    ν.coefficientMap (Finsupp.single x α) y = op (ν.ν x y) • α := by
  classical
  rw [coefficientMap_single]
  simp only [Finsupp.sum_apply, Finsupp.single_apply, Finsupp.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp_all

/-- The coefficient map only depends on the rows: continuation cocycles with the same rows, out of
possibly different twisting cocycles on the same generators, have the same coefficient map. -/
theorem coefficientMap_eq_of_ν_eq {mP' : RowFiniteTwistingCocycle 𝒜 d P indP}
    (μ : RowFiniteContinuationCocycle mP' mQ) (h : ν.ν = μ.ν) :
    ν.coefficientMap (M := M) = μ.coefficientMap :=
  Finsupp.lhom_ext fun x α ↦ by rw [coefficientMap_single, coefficientMap_single, h]

/-- The identity continuation induces the identity on coefficient vectors. -/
@[simp]
theorem coefficientMap_refl (m : RowFiniteTwistingCocycle 𝒜 d P indP) (hA : IsDGAlgebra 𝒜 d) :
    (refl m hA).coefficientMap (M := M) = LinearMap.id := by
  classical
  apply Finsupp.lhom_ext
  intro x α
  ext y
  simp [Finsupp.single_apply, apply_ite op]

/-- Composition of row substitutions induces composition on coefficient vectors. -/
@[simp]
theorem coefficientMap_comp (μ : RowFiniteContinuationCocycle mQ mS) (hA : IsDGAlgebra 𝒜 d) :
    (ν.comp μ hA).coefficientMap (M := M) = μ.coefficientMap ∘ₗ ν.coefficientMap := by
  apply Finsupp.lhom_ext
  intro x α
  rw [single_eq_finsuppScalarRight_tmul R A M P x α, LinearMap.comp_apply,
    coefficientMap_tmul, coefficientMap_tmul,
    coefficientMap_tmul]
  simp only [Finsupp.linearCombination_single, one_smul, comp_ν]

/-- Continuation is natural in the coefficients: it commutes with applying a right-module map to
every coefficient. -/
theorem coefficientMap_mapRange {N : Type*} [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N]
    [IsScalarTower R Aᵐᵒᵖ N] (f : M →ₗ[Aᵐᵒᵖ] N) (g : P →₀ M) :
    ν.coefficientMap (Finsupp.mapRange.linearMap (f.restrictScalars R) g) =
      Finsupp.mapRange.linearMap (f.restrictScalars R) (ν.coefficientMap g) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g g' hg hg' => simp only [map_add, hg, hg']
  | single x α =>
    ext y
    simp

/-- On finite bases, the actual finite-support/function equivalence recovers the original
continuation map, with the same right action and no extra sign. -/
theorem linearEquivFunOnFinite_coefficientMap [Fintype P] [Finite Q] (f : P →₀ M) :
    Finsupp.linearEquivFunOnFinite R M Q (ν.coefficientMap f) =
      continuationMap R M (fun x y ↦ ν.ν x y) (Finsupp.linearEquivFunOnFinite R M P f) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single x α =>
    rw [Finsupp.linearEquivFunOnFinite_single]
    ext y
    rw [continuationMap_single_apply]
    exact coefficientMap_single_apply ν x α y

/-- A row-finite continuation cocycle whose rows at the generators of `s` are carried by `t` sends
coefficient vectors carried by `s` to coefficient vectors carried by `t`. -/
theorem coefficientMap_mem_supported {s : Set P} {t : Set Q}
    (hν : ∀ x ∈ s, ν.ν x ∈ Finsupp.supported A A t) {f : P →₀ M}
    (hf : f ∈ Finsupp.supported M R s) : ν.coefficientMap f ∈ Finsupp.supported M R t := by
  rw [← Finsupp.sum_single f, map_finsuppSum]
  refine Submodule.sum_mem _ fun x hx ↦ ?_
  dsimp only
  rw [coefficientMap_single]
  exact Submodule.sum_mem _ fun y hy ↦ Finsupp.single_mem_supported R _
    ((Finsupp.mem_supported A _).1 (hν x ((Finsupp.mem_supported R f).1 hf hx)) hy)

/-- A row-finite continuation cocycle with no entries strictly increasing the index sends
coefficient vectors carried by generators of index at most `p` to coefficient vectors carried by
generators of index at most `p`. -/
theorem coefficientMap_mem_rowFiniteIndexFiltration (hν : ∀ x y, indP x < indQ y → ν.ν x y = 0)
    {p : ℤ} {f : P →₀ M} (hf : f ∈ rowFiniteIndexFiltration (R := R) indP p) :
    ν.coefficientMap f ∈ rowFiniteIndexFiltration (R := R) indQ p := by
  rw [rowFiniteIndexFiltration_eq_supported] at hf ⊢
  exact ν.coefficientMap_mem_supported (fun x hx ↦ (Finsupp.mem_supported' A _).2 fun y hy ↦
    hν x y (lt_of_le_of_lt hx (not_le.1 hy))) hf

variable {ℳ : ℤ → Submodule R M}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]

/-- The continuation map with right-module coefficients preserves total degree. -/
theorem coefficientMap_mem_totalGrading {n : ℤ} {f : P →₀ M}
    (hf : f ∈ rowFiniteTotalGrading ℳ indP n) :
    ν.coefficientMap f ∈ rowFiniteTotalGrading ℳ indQ n := by
  classical
  rw [mem_rowFiniteTotalGrading_iff] at hf ⊢
  intro y
  rw [← Finsupp.sum_single f, Finsupp.sum, map_sum]
  rw [_root_.sum_apply]
  simp only [coefficientMap_single_apply]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  have := op_smul_mem_of_mem_graded (ν.mem_graded x y) (hf x)
  convert this using 2; ring

variable [DirectSum.Decomposition ℳ]
  {hA : IsDGAlgebra 𝒜 d} {dM : M →ₗ[R] M} (hM : IsDGRightModule hA ℳ dM)

/-- Tensor functoriality gives the chain-map equation with arbitrary DG right coefficients. -/
theorem coefficientMap_differential (f : P →₀ M) :
    mQ.coefficientDifferential hM (ν.coefficientMap f) =
      ν.coefficientMap (mP.coefficientDifferential hM f) := by
  have hgd : rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m ∘ₗ
      (Finsupp.linearCombination A ν.ν).restrictScalars R =
      (Finsupp.linearCombination A ν.ν).restrictScalars R ∘ₗ
        rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m := by
    apply LinearMap.ext
    intro g
    exact ν.linearCombination_differential hA g
  have hd : differential hM (mQ.isDGLeftModule_rowFiniteTwistedDifferential hA) ∘ₗ
      ν.tensorMap = ν.tensorMap ∘ₗ
        differential hM (mP.isDGLeftModule_rowFiniteTwistedDifferential hA) :=
    differential_naturality hM (mP.isDGLeftModule_rowFiniteTwistedDifferential hA)
      hM (mQ.isDGLeftModule_rowFiniteTwistedDifferential hA)
      LinearMap.id ((Finsupp.linearCombination A ν.ν).restrictScalars R)
      (fun _ _ ↦ rfl) (fun a g ↦ by simp only [LinearMap.restrictScalars_apply, map_smul])
      (LinearMap.isHomogeneous_id ℳ) rfl hgd
  rw [← (finsuppScalarRight R A M P).apply_symm_apply f,
    coefficientMap_finsuppScalarRight, mQ.coefficientDifferential_finsuppScalarRight,
    mP.coefficientDifferential_finsuppScalarRight, coefficientMap_finsuppScalarRight]
  exact congrArg (finsuppScalarRight R A M Q)
    (LinearMap.congr_fun hd ((finsuppScalarRight R A M P).symm f))

end Coefficients

end RowFiniteContinuationCocycle

namespace ContinuationCocycle

variable [Fintype P] [Fintype Q]
  {mP : TwistingCocycle 𝒜 d P indP} {mQ : TwistingCocycle 𝒜 d Q indQ}

/-- On finite bases, the generator equation of a row-finite continuation cocycle at `x` is the
continuation equation for the entries of the row of `x`. -/
private theorem rowFiniteTwistedDifferential_eq_iff (ν : P → Q →₀ A)
    (hν : ∀ x y, ν x y ∈ 𝒜 (indQ y - indP x)) (x : P) :
    rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.toRowFinite.m (ν x) =
        Finsupp.linearCombination A ν (mP.toRowFinite.m x) ↔
      ∀ y, d (ν x y) = ∑ z, mP.m x z * ν z y +
        ∑ z, (indP x - indQ z - 1).negOnePow • (ν x z * mQ.m z y) := by
  rw [RowFiniteContinuationCocycle.continuation_iff ν hν, Finsupp.ext_iff]
  refine forall_congr' fun y ↦ ?_
  simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
    Finsupp.linearCombination_apply, Finsupp.sum_apply, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul, TwistingCocycle.toRowFinite_m]
  rw [Finsupp.sum_fintype _ _ (by intro z; simp),
    Finsupp.sum_fintype _ _ (by intro z; simp)]
  simp only [TwistingCocycle.toRowFinite_m]

/-- A finite continuation cocycle defines finite continuation rows for the row-finite models. -/
def toRowFinite (ν : ContinuationCocycle mP mQ) :
    RowFiniteContinuationCocycle mP.toRowFinite mQ.toRowFinite where
  ν x := (Finsupp.linearEquivFunOnFinite R A Q).symm (ν.ν x)
  mem_graded x y := ν.mem_graded x y
  continuation x := by
    refine (rowFiniteTwistedDifferential_eq_iff
      (fun x ↦ (Finsupp.linearEquivFunOnFinite R A Q).symm (ν.ν x)) ν.mem_graded x).2 fun y ↦ ?_
    simpa only [Finsupp.linearEquivFunOnFinite_symm_apply] using ν.continuation x y

@[simp]
theorem toRowFinite_ν (ν : ContinuationCocycle mP mQ) (x : P) (y : Q) :
    ν.toRowFinite.ν x y = ν.ν x y := (rfl)

/-- **A row-finite continuation cocycle on finite bases, as a continuation cocycle**: the inverse of
`toRowFinite`. -/
def ofRowFinite (ν : RowFiniteContinuationCocycle mP.toRowFinite mQ.toRowFinite) :
    ContinuationCocycle mP mQ where
  ν x y := ν.ν x y
  mem_graded := ν.mem_graded
  continuation x := (rowFiniteTwistedDifferential_eq_iff _ ν.mem_graded x).1 (ν.continuation x)

@[simp]
theorem ofRowFinite_ν (ν : RowFiniteContinuationCocycle mP.toRowFinite mQ.toRowFinite) (x : P)
    (y : Q) : (ofRowFinite ν).ν x y = ν.ν x y := (rfl)

@[simp]
theorem toRowFinite_ofRowFinite
    (ν : RowFiniteContinuationCocycle mP.toRowFinite mQ.toRowFinite) :
    (ofRowFinite ν).toRowFinite = ν := by
  ext x y
  rw [toRowFinite_ν, ofRowFinite_ν]

@[simp]
theorem ofRowFinite_toRowFinite (ν : ContinuationCocycle mP mQ) :
    ofRowFinite ν.toRowFinite = ν :=
  ext fun x y ↦ by simp

/-- The row-finite form of the identity continuation cocycle is the identity. -/
@[simp]
theorem toRowFinite_refl [DecidableEq P] (hA : IsDGAlgebra 𝒜 d) :
    (refl hA.map_one_eq_zero mP).toRowFinite = .refl mP.toRowFinite hA := by
  ext x y
  simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]

/-- The row-finite form of a composite of continuation cocycles is the composite. -/
@[simp]
theorem toRowFinite_comp {S : Type*} [Fintype S] {indS : S → ℤ} {mS : TwistingCocycle 𝒜 d S indS}
    (hA : IsDGAlgebra 𝒜 d) (ν : ContinuationCocycle mP mQ) (μ : ContinuationCocycle mQ mS) :
    (ν.comp hA μ).toRowFinite = ν.toRowFinite.comp μ.toRowFinite hA := by
  ext x y
  rw [toRowFinite_ν, comp_ν_apply, RowFiniteContinuationCocycle.comp_ν,
    Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

section Coefficients

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The coefficient map of the row-finite form of a continuation cocycle on finite sets is its
continuation map, read on finitely supported coefficient vectors. -/
@[simp]
theorem coefficientMap_toRowFinite (ν : ContinuationCocycle mP mQ) (u : P →₀ M) :
    ν.toRowFinite.coefficientMap u =
      (Finsupp.linearEquivFunOnFinite R M Q).symm (continuationMap R M ν.ν u) :=
  (Finsupp.linearEquivFunOnFinite R M Q).eq_symm_apply.mpr
    (ν.toRowFinite.linearEquivFunOnFinite_coefficientMap u)

end Coefficients

end ContinuationCocycle

end TauCeti
