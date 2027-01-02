/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Family.Product
public import TauCeti.Geometry.Manifold.ContMDiff.Family
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Chart

/-!
# The mod-two pair-of-pants product in a closed symplectic manifold

Let `(M, σ)` be a closed connected symplectic manifold of dimension `2n`, and let `K` and `J` be
smooth Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, equal to `H_q(t) dt` and `J_q(t)` far out
on every end `q`, with `J` tamed by `σ` and isolated one-periodic orbits of the `H_q`, for instance
nondegenerate ones. The Floer chains of `H_q` modulo two are the completed combinations of the
capped contractible orbits `p` of `H_q`, that is, functions `a(p)` with values in `ZMod 2` whose
support contains finitely many `p` of action at least any given level (`TauCeti.NovikovModule` for
the potential `TauCeti.Floer.CappedOrbit.hamiltonianAction`). This file defines the pair-of-pants
product

`(a ⋆ b)(p_∞) = ∑ a(p_0) b(p_1) #{u}`,

where `u` runs over the rigid Floer pairs of pants with input orbits `p_0`, `p_1` and output orbit
`p_∞` for which the cap of `p_∞` is glued from those of `p_0` and `p_1` along `u`. The numbers are
the counts of `TauCeti.SmoothTwoForm.pairOfPantsCount` in the class `0`, read modulo two, so this is
the operation of `TauCeti.Floer.classCountKernel` for these counts.

One choice of data is a constant family over a point, and the product is defined as the operation
`TauCeti.SmoothTwoForm.pairOfPantsFamilyProduct` of this family. Its properties are those of the
operations of families in this case.

* **The product is defined.** The energy identity gives `A(p_∞) ≤ A(p_0) + A(p_1) + C` if the
  coefficient is nonzero, with a constant `C` which depends only on `K`. For fixed `p_0` and `p_1`
  only finitely many `p_∞` of action at least a given level have a nonzero coefficient, by
  compactness, also if the periods of the action are dense in `ℝ`. So the coefficients of `a ⋆ b`
  are finite sums, and `a ⋆ b` is again a completed combination.
* **It is Novikov-bilinear.** Recapping `p_0` by `B_0` and `p_1` by `B_1` is recapping `p_∞` by
  `B_0 + B_1`, so the product is bilinear over the Floer Novikov ring of `M` over `ZMod 2`. It is
  defined without reference caps. The entries of its matrix for a choice of reference caps are the
  series `∑_A n(x_0, x_1; x_∞; A) e^(-A)` of the counts in the classes `A`.
* **It is filtered and graded.** The product sends chains of actions at most `D₀` and `D₁` to a
  chain of action at most `D₀ + D₁ + C`, and it adds the cochain degrees `n - μ`.

The coefficients are numbers of solutions when these are finite in number: see
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Finite` for regular data in
monotone manifolds, under hypotheses on the indices of the solutions. A coefficient for which there
are infinitely many solutions is `0` by convention, and then the product has no geometric meaning.
The construction itself does not need the finiteness. That the product satisfies the Leibniz rule
for the Floer differentials is not proved here.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `rigidCappedPairOfPantsSpace`: the rigid Floer pairs of pants with given capped orbits.
* `pairOfPantsKernel`: the coefficient of a capped output orbit in the product of two capped input
  orbits.
* `pairOfPantsProduct`: the product of completed chains.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `pairOfPantsKernel_def`, `pairOfPantsKernel_mk`: the coefficients as a kernel of
  `TauCeti.Floer.classCountKernel` and as counts.
* `pairOfPantsKernel_eq_ncard`: the coefficients as numbers of elements of
  `rigidCappedPairOfPantsSpace`.
* `finite_setOf_nonempty_rigidCappedPairOfPantsSpace_and_le_hamiltonianAction`: only finitely many
  capped outputs of action at least a given level have a rigid Floer pair of pants.
* `pairOfPantsKernel_vadd`: the recapping law of the coefficients, with
  `pairOfPantsKernel_vadd_left` and `pairOfPantsKernel_vadd_right` for one input and the output.
* `rigidCappedPairOfPantsFamilySpace_singleton`, `pairOfPantsFamilyKernel_singleton`,
  `pairOfPantsFamilyProduct_singleton`: the rigid solutions of a family over a point are the rigid
  Floer pairs of pants for the data at this point, and the operation of the family is the
  pair-of-pants product for these data.
* `pairOfPantsKernel_mem_novikovModule`: the product of two capped orbits is a completed
  combination.
* `pairOfPantsProduct_apply_val`: the coefficients of a product.
* `pairOfPantsProduct_ofFinsupp_single_val`: the product of two capped orbits.
* `coeff_coordinates_pairOfPantsProduct_basis`: the matrix of the product.
* `pairOfPantsProduct_mem_potentialFiltration`: the shift of the action filtration.
* `pairOfPantsProduct_mem_gradeBy`: the product adds cochain degrees.
* `continuous_pairOfPantsProduct`: joint continuity.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995).
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the completed Floer complex.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer NovikovModule TauCeti.ThricePuncturedSphere.Puncture

section Kernel

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ}
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (K : ℂ → M → ℂ →L[ℝ] ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))

/-- The **rigid Floer pairs of pants with given capped orbits**: the maps `S → M` which are Floer
pairs of pants of index `0` with the orbits of the capped orbits `p_0`, `p_1` at the inputs and
`p_∞` at the output, and for which the cap of `p_∞` is glued from those of `p_0` and `p_1`, so that
their class relative to the three caps is zero. -/
def rigidCappedPairOfPantsSpace
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    Set C(thricePuncturedSphereReal, M) :=
  let p : ∀ q, CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t) := Puncture.rec p₀ p₁ p₂
  rigidFloerPairOfPantsSpace hσ hc hHs K J (x := fun q ↦ (p q).1) (fun q ↦ (p q).2) 0

/-- The defining equation of `TauCeti.SmoothTwoForm.rigidCappedPairOfPantsSpace`: with
`p = Puncture.rec p₀ p₁ p₂`, the rigid Floer pairs of pants of class `0` relative to the caps of
`p`. -/
theorem rigidCappedPairOfPantsSpace_def
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    rigidCappedPairOfPantsSpace hσ hc hHs K J p₀ p₁ p₂ =
      rigidFloerPairOfPantsSpace hσ hc hHs K J
        (x := fun q ↦ (Puncture.rec p₀ p₁ p₂ q :
          CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)).1)
        (fun q ↦ (Puncture.rec p₀ p₁ p₂ q :
          CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)).2) 0 :=
  (rfl)

/-- **The rigid solutions over a point.** Over a point of a zero-dimensional space of parameters,
the rigid solutions of a family with given capped orbits are the rigid Floer pairs of pants with
these capped orbits for the data at this point. -/
theorem rigidCappedPairOfPantsFamilySpace_singleton {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (K : P → ℂ → M → ℂ →L[ℝ] ℝ)
    (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (hP : Module.finrank ℝ P = 0) (p : P)
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    rigidCappedPairOfPantsFamilySpace hσ hc hHs K J {p} p₀ p₁ p₂ =
      Prod.mk p '' rigidCappedPairOfPantsSpace hσ hc hHs (K p) (J p) p₀ p₁ p₂ := by
  rw [rigidCappedPairOfPantsSpace_def, rigidCappedPairOfPantsFamilySpace_def,
    rigidFloerPairOfPantsFamilySpace_singleton _ _ _ _ _ _ _ hP]

/-- The rigid Floer pairs of pants for one choice of data are the rigid solutions of the constant
family over a point. -/
private theorem rigidCappedPairOfPantsSpace_eq_preimage
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    rigidCappedPairOfPantsSpace hσ hc hHs K J p₀ p₁ p₂ = Prod.mk 0 ⁻¹'
      rigidCappedPairOfPantsFamilySpace hσ hc hHs (fun _ : Unit ↦ K) (fun _ ↦ J) {0} p₀ p₁ p₂ := by
  rw [rigidCappedPairOfPantsFamilySpace_singleton _ _ _ _ _ Module.finrank_zero_of_subsingleton,
    preimage_image_eq _ (Prod.mk_right_injective _)]

/-- For orbits `x_q` with cap classes `κ_q`, the rigid Floer pairs of pants with these capped orbits
are those of class `0`. -/
theorem rigidCappedPairOfPantsSpace_mk
    {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    rigidCappedPairOfPantsSpace hσ hc hHs K J ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩
      ⟨x .inf, κ .inf⟩ = rigidFloerPairOfPantsSpace hσ hc hHs K J κ 0 := by
  rw [rigidCappedPairOfPantsSpace_eq_preimage, rigidCappedPairOfPantsFamilySpace_mk,
    rigidFloerPairOfPantsFamilySpace_singleton _ _ _ _ _ _ _ Module.finrank_zero_of_subsingleton,
    preimage_image_eq _ (Prod.mk_right_injective _)]

/-- **The coefficients of the pair-of-pants product.** The coefficient of the capped orbit `p_∞` of
`H_∞` in the product of the capped orbits `p_0` of `H_0` and `p_1` of `H_1` is the number modulo two
of the rigid Floer pairs of pants `u` with these orbits whose class relative to the three caps is
zero, that is, for which the cap of `p_∞` is glued from those of `p_0` and `p_1` along `u`. The
number is read as `0` if there are infinitely many such solutions, as in
`TauCeti.SmoothTwoForm.pairOfPantsCount`. -/
def pairOfPantsKernel (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) : ZMod 2 :=
  classCountKernel (fun _ κ A ↦ (pairOfPantsCount hσ hc hHs K J κ A : ZMod 2)) p₀ p₁ p₂

/-- The defining equation of `TauCeti.SmoothTwoForm.pairOfPantsKernel`: it is the kernel of
`TauCeti.Floer.classCountKernel` for the counts modulo two. -/
theorem pairOfPantsKernel_def : pairOfPantsKernel (a := a) hσ hc hHs K J =
    classCountKernel (fun _ κ A ↦ (pairOfPantsCount hσ hc hHs K J κ A : ZMod 2)) := (rfl)

/-- The coefficient of the pair-of-pants product at three capped orbits is the number modulo two of
the rigid Floer pairs of pants with these capped orbits, read as `0` if there are infinitely
many. -/
theorem pairOfPantsKernel_eq_ncard
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    pairOfPantsKernel hσ hc hHs K J p₀ p₁ p₂ =
      (rigidCappedPairOfPantsSpace hσ hc hHs K J p₀ p₁ p₂).ncard := by
  rw [pairOfPantsKernel_def, classCountKernel_def, pairOfPantsCount_def,
    rigidCappedPairOfPantsSpace_def]

/-- The coefficients of the pair-of-pants product at orbits `x_q` with cap classes `κ_q` are the
counts of `TauCeti.SmoothTwoForm.pairOfPantsCount` in the class `0`, modulo two. -/
@[simp]
theorem pairOfPantsKernel_mk
    {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    pairOfPantsKernel hσ hc hHs K J ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩ ⟨x .inf, κ .inf⟩ =
      pairOfPantsCount hσ hc hHs K J κ 0 :=
  classCountKernel_mk _ κ

/-- **The coefficients over a point.** Over a point of a zero-dimensional space of parameters, the
coefficients of the operation of a family are those of the pair-of-pants product for the data at
this point. -/
theorem pairOfPantsFamilyKernel_singleton {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (K : P → ℂ → M → ℂ →L[ℝ] ℝ)
    (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (hP : Module.finrank ℝ P = 0) (p : P) :
    pairOfPantsFamilyKernel (a := a) hσ hc hHs K J {p} =
      pairOfPantsKernel hσ hc hHs (K p) (J p) := by
  funext p₀ p₁ p₂
  let p' : ∀ q, CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t) := Puncture.rec p₀ p₁ p₂
  exact (pairOfPantsFamilyKernel_mk hσ hc hHs K J {p} fun q ↦ (p' q).2).trans <|
    (congrArg _ (pairOfPantsFamilyCount_singleton hσ hc hHs _ 0 K J hP p)).trans
      (pairOfPantsKernel_mk hσ hc hHs (K p) (J p) fun q ↦ (p' q).2).symm

/-- The coefficients of the pair-of-pants product are those of the constant family over a point. -/
private theorem pairOfPantsFamilyKernel_const :
    pairOfPantsFamilyKernel (a := a) hσ hc hHs (fun _ : Unit ↦ K) (fun _ ↦ J) {0} =
      pairOfPantsKernel hσ hc hHs K J :=
  pairOfPantsFamilyKernel_singleton hσ hc hHs _ _ Module.finrank_zero_of_subsingleton 0

variable {hσ hc hHs K J}

/-- There is a rigid solution of the constant family over a point if there is a rigid Floer pair of
pants with the same capped orbits. -/
private theorem nonempty_rigidCappedPairOfPantsFamilySpace_const
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t)}
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)}
    {p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)}
    (h : (rigidCappedPairOfPantsSpace hσ hc hHs K J p₀ p₁ p₂).Nonempty) :
    (rigidCappedPairOfPantsFamilySpace hσ hc hHs (fun _ : Unit ↦ K) (fun _ ↦ J) {0}
      p₀ p₁ p₂).Nonempty := by
  rw [rigidCappedPairOfPantsFamilySpace_singleton _ _ _ _ _ Module.finrank_zero_of_subsingleton]
  exact h.image _

/-- A map `S → M` is a rigid Floer pair of pants with the capped orbits `p_0`, `p_1` and `p_∞`
exactly when it is the restriction of a Floer pair of pants `u` with these orbits, of index `0` and
of class `0` relative to their caps, where `p = Puncture.rec p₀ p₁ p₂`. -/
@[simp]
theorem mem_rigidCappedPairOfPantsSpace
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t)}
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)}
    {p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)}
    {f : C(thricePuncturedSphereReal, M)} :
    f ∈ rigidCappedPairOfPantsSpace hσ hc hHs K J p₀ p₁ p₂ ↔ ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ K J (fun q t ↦ (Puncture.rec p₀ p₁ p₂ q :
        CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)).1.val (q.endSign * t)) u),
      hu.index hσ hc hHs (fun q ↦ (Puncture.rec p₀ p₁ p₂ q :
          CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)).2) = 0 ∧
        hu.productClass (fun q ↦ (Puncture.rec p₀ p₁ p₂ q :
          CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)).2) = 0 ∧ ∀ z, f z = u z := by
  rw [rigidCappedPairOfPantsSpace_def, mem_rigidFloerPairOfPantsSpace]

/-- If a coefficient of the pair-of-pants product is nonzero, there is a rigid Floer pair of pants
with the three capped orbits. -/
theorem nonempty_rigidCappedPairOfPantsSpace_of_pairOfPantsKernel_ne_zero
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t)}
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)}
    {p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)}
    (h : pairOfPantsKernel hσ hc hHs K J p₀ p₁ p₂ ≠ 0) :
    (rigidCappedPairOfPantsSpace hσ hc hHs K J p₀ p₁ p₂).Nonempty :=
  nonempty_of_ncard_ne_zero fun h₀ ↦ h (by rw [pairOfPantsKernel_eq_ncard, h₀, Nat.cast_zero])

/-- **The degree of a rigid Floer pair of pants.** If there is a rigid Floer pair of pants with the
capped orbits `p_0`, `p_1` and `p_∞`, then `μ(p_∞) = μ(p_0) + μ(p_1) - n`, where `2n` is the
dimension of the manifold. -/
theorem hamiltonianGrading_eq_of_nonempty_rigidCappedPairOfPantsSpace
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t)}
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)}
    {p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)}
    (h : (rigidCappedPairOfPantsSpace hσ hc hHs K J p₀ p₁ p₂).Nonempty) :
    CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p₂ =
      CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p₀ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p₁ - (Module.finrank ℝ E / 2 : ℕ) := by
  simpa [Module.finrank_zero_of_subsingleton] using
    hamiltonianGrading_eq_of_nonempty_rigidCappedPairOfPantsFamilySpace
      (nonempty_rigidCappedPairOfPantsFamilySpace_const h)

/-- **The degree of the coefficients.** If the coefficient of `p_∞` in the product of `p_0` and
`p_1` is nonzero, then `μ(p_∞) = μ(p_0) + μ(p_1) - n`, where `2n` is the dimension of the
manifold. -/
theorem hamiltonianGrading_eq_of_pairOfPantsKernel_ne_zero
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t)}
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)}
    {p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)}
    (h : pairOfPantsKernel hσ hc hHs K J p₀ p₁ p₂ ≠ 0) :
    CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p₂ =
      CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p₀ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p₁ - (Module.finrank ℝ E / 2 : ℕ) :=
  hamiltonianGrading_eq_of_nonempty_rigidCappedPairOfPantsSpace
    (nonempty_rigidCappedPairOfPantsSpace_of_pairOfPantsKernel_ne_zero h)

section Recapping

variable [PathConnectedSpace M]

variable (hσ hc hHs K J)

/-- The counts modulo two satisfy the recapping law of
`TauCeti.SmoothTwoForm.pairOfPantsCount_vadd`, in the form in which `TauCeti.Floer.classCountKernel`
uses it. -/
private theorem natCast_pairOfPantsCount_vadd
    (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
    (κ : ∀ q, OrbitCapClass a c (x q)) (A : SphericalPeriodGroup a c)
    (B : Puncture → SphericalPeriodGroup a c) :
    (pairOfPantsCount hσ hc hHs K J (fun q ↦ B q +ᵥ κ q) A : ZMod 2) =
      pairOfPantsCount hσ hc hHs K J κ (A + B .zero + B .one - B .inf) := by
  rw [pairOfPantsCount_vadd]

/-- **The recapping law of the rigid spaces.** Recapping the inputs by `B₀` and `B₁`, and the output
by `B₀ + B₁`, does not change the rigid Floer pairs of pants. -/
theorem rigidCappedPairOfPantsSpace_vadd (B₀ B₁ : SphericalPeriodGroup a c)
    (x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .zero t)) 1)
    (κ₀ : OrbitCapClass a c x₀)
    (x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .one t)) 1)
    (κ₁ : OrbitCapClass a c x₁)
    (x₂ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .inf t)) 1)
    (κ₂ : OrbitCapClass a c x₂) :
    rigidCappedPairOfPantsSpace hσ hc hHs K J ⟨x₀, B₀ +ᵥ κ₀⟩ ⟨x₁, B₁ +ᵥ κ₁⟩
      ⟨x₂, (B₀ + B₁) +ᵥ κ₂⟩ =
        rigidCappedPairOfPantsSpace hσ hc hHs K J ⟨x₀, κ₀⟩ ⟨x₁, κ₁⟩ ⟨x₂, κ₂⟩ := by
  simp only [rigidCappedPairOfPantsSpace_eq_preimage, rigidCappedPairOfPantsFamilySpace_vadd]

/-- **The rigid spaces at a recapped output.** Relative to reference caps `κ_q`, the rigid Floer
pairs of pants whose output is recapped by `B` are those of class `-B`. -/
theorem rigidCappedPairOfPantsSpace_vadd_inf
    {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    rigidCappedPairOfPantsSpace hσ hc hHs K J ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩
      ⟨x .inf, B +ᵥ κ .inf⟩ = rigidFloerPairOfPantsSpace hσ hc hHs K J κ (-B) := by
  rw [rigidCappedPairOfPantsSpace_eq_preimage, rigidCappedPairOfPantsFamilySpace_vadd_inf,
    rigidFloerPairOfPantsFamilySpace_singleton _ _ _ _ _ _ _ Module.finrank_zero_of_subsingleton,
    preimage_image_eq _ (Prod.mk_right_injective _)]

/-- **The recapping law of the coefficients.** Recapping the inputs by `B₀` and `B₁`, and the output
by `B₀ + B₁`, does not change the coefficients of the pair-of-pants product. -/
theorem pairOfPantsKernel_vadd (B₀ B₁ : SphericalPeriodGroup a c)
    (x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .zero t)) 1)
    (κ₀ : OrbitCapClass a c x₀)
    (x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .one t)) 1)
    (κ₁ : OrbitCapClass a c x₁)
    (x₂ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .inf t)) 1)
    (κ₂ : OrbitCapClass a c x₂) :
    pairOfPantsKernel hσ hc hHs K J ⟨x₀, B₀ +ᵥ κ₀⟩ ⟨x₁, B₁ +ᵥ κ₁⟩ ⟨x₂, (B₀ + B₁) +ᵥ κ₂⟩ =
      pairOfPantsKernel hσ hc hHs K J ⟨x₀, κ₀⟩ ⟨x₁, κ₁⟩ ⟨x₂, κ₂⟩ :=
  classCountKernel_vadd_add (X := fun q t ↦ σ.hamiltonianVectorField (H q t))
    (natCast_pairOfPantsCount_vadd hσ hc hHs K J) B₀ B₁ x₀ κ₀ x₁ κ₁ x₂ κ₂

/-- Recapping the first input and the output by `B` does not change the coefficients. -/
@[simp]
theorem pairOfPantsKernel_vadd_left (B : SphericalPeriodGroup a c)
    (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .zero t)) 1)
    (κ : OrbitCapClass a c y) (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (z : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .inf t)) 1)
    (κ' : OrbitCapClass a c z) :
    pairOfPantsKernel hσ hc hHs K J ⟨y, B +ᵥ κ⟩ p₁ ⟨z, B +ᵥ κ'⟩ =
      pairOfPantsKernel hσ hc hHs K J ⟨y, κ⟩ p₁ ⟨z, κ'⟩ :=
  classCountKernel_vadd_left (X := fun q t ↦ σ.hamiltonianVectorField (H q t))
    (natCast_pairOfPantsCount_vadd hσ hc hHs K J) B y κ p₁ z κ'

/-- Recapping the second input and the output by `B` does not change the coefficients. -/
@[simp]
theorem pairOfPantsKernel_vadd_right (B : SphericalPeriodGroup a c)
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .one t)) 1)
    (κ : OrbitCapClass a c y)
    (z : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .inf t)) 1)
    (κ' : OrbitCapClass a c z) :
    pairOfPantsKernel hσ hc hHs K J p₀ ⟨y, B +ᵥ κ⟩ ⟨z, B +ᵥ κ'⟩ =
      pairOfPantsKernel hσ hc hHs K J p₀ ⟨y, κ⟩ ⟨z, κ'⟩ :=
  classCountKernel_vadd_right (X := fun q t ↦ σ.hamiltonianVectorField (H q t))
    (natCast_pairOfPantsCount_vadd hσ hc hHs K J) B p₀ y κ z κ'

/-- **The coefficients at a recapped output.** Relative to reference caps `κ_q`, the coefficient of
the output recapped by `B` is the count of rigid Floer pairs of pants in the class `-B`. -/
theorem pairOfPantsKernel_vadd_inf
    {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    pairOfPantsKernel hσ hc hHs K J ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩ ⟨x .inf, B +ᵥ κ .inf⟩ =
      pairOfPantsCount hσ hc hHs K J κ (-B) :=
  classCountKernel_vadd_inf (natCast_pairOfPantsCount_vadd hσ hc hHs K J) κ B

end Recapping

section Action

variable (hσ hc hHs) {T₀ : ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)

include ha hK hKH hH hJ hJt hJe

/-- **The action of the output of a rigid Floer pair of pants.** Suppose that the integrated
curvature of `K` along every map `S → M` is at least `-C`. If there is a rigid Floer pair of pants
with the capped orbits `p_0`, `p_1` and `p_∞`, then `A(p_∞) ≤ A(p_0) + A(p_1) + C`. -/
theorem hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsSpace {C : ℝ}
    (hC : ∀ u : ℝ × ℝ → M, ContinuousOn u thricePuncturedSphereReal →
      -C ≤ ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t))
    (h : (rigidCappedPairOfPantsSpace hσ hc hHs K J p₀ p₁ p₂).Nonempty) :
    CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
      CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
        CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + C :=
  hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsFamilySpace (K := fun _ : Unit ↦ K)
    (J := fun _ ↦ J) (C := {0}) hσ hc hHs ha (fun _ _ ↦ hKH) hH (fun _ _ ↦ hJ) (fun _ _ ↦ hJt)
    (fun _ _ ↦ hJe) (fun _ _ ↦ hK) (fun _ _ ↦ hC) p₀ p₁ p₂
    (nonempty_rigidCappedPairOfPantsFamilySpace_const h)

/-- Rigid Floer pairs of pants satisfy the action bound of
`TauCeti.SmoothTwoForm.hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsSpace` for some
constant. -/
theorem exists_hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsSpace :
    ∃ C : ℝ, ∀ (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
      (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
      (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)),
      (rigidCappedPairOfPantsSpace hσ hc hHs K J p₀ p₁ p₂).Nonempty →
        CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
          CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
            CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + C := by
  obtain ⟨C, hC⟩ := exists_hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsFamilySpace
    (K := fun _ : Unit ↦ K) (J := fun _ ↦ J) (C := {0}) hσ hc hHs ha (fun _ _ ↦ hKH) hH
    (fun _ _ ↦ hJ) (fun _ _ ↦ hJt) (fun _ _ ↦ hJe) isOpen_univ isCompact_singleton (subset_univ _)
    fun _ _ z hz x v ↦ (hK z hz x v).contMDiffAt_prod_prod_const
  exact ⟨C, fun p₀ p₁ p₂ h ↦ hC p₀ p₁ p₂ (nonempty_rigidCappedPairOfPantsFamilySpace_const h)⟩

/-- **The action bound of the coefficients.** Suppose that the integrated curvature of `K` along
every map `S → M` is at least `-C`. If the coefficient of `p_∞` in the product of `p_0` and `p_1` is
nonzero, then `A(p_∞) ≤ A(p_0) + A(p_1) + C`. -/
theorem hamiltonianAction_le_of_pairOfPantsKernel_ne_zero {C : ℝ}
    (hC : ∀ u : ℝ × ℝ → M, ContinuousOn u thricePuncturedSphereReal →
      -C ≤ ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t))
    (h : pairOfPantsKernel hσ hc hHs K J p₀ p₁ p₂ ≠ 0) :
    CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
      CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
        CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + C :=
  hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsSpace hσ hc hHs ha hK hKH hH hJ hJt hJe hC
    p₀ p₁ p₂ (nonempty_rigidCappedPairOfPantsSpace_of_pairOfPantsKernel_ne_zero h)

/-- The coefficients of the pair-of-pants product satisfy the action bound of
`TauCeti.SmoothTwoForm.hamiltonianAction_le_of_pairOfPantsKernel_ne_zero` for some constant. -/
theorem exists_hamiltonianAction_le_of_pairOfPantsKernel_ne_zero :
    ∃ C : ℝ, ∀ (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
      (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
      (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)),
      pairOfPantsKernel hσ hc hHs K J p₀ p₁ p₂ ≠ 0 →
        CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
          CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
            CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + C := by
  obtain ⟨C, hC⟩ := exists_hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsSpace hσ hc hHs ha
    hK hKH hH hJ hJt hJe
  exact ⟨C, fun p₀ p₁ p₂ h ↦
    hC p₀ p₁ p₂ (nonempty_rigidCappedPairOfPantsSpace_of_pairOfPantsKernel_ne_zero h)⟩

end Action

end Kernel

section Product

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

section Datum

variable {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)

variable
  (hiso : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    ∀ᶠ z in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      y' 0 = z → y' = y)

include ha hK hKH hH hJ hJt hJe hiso

/-- **Finitely many outputs above every action level.** For capped input orbits `p_0` and `p_1` and
every `T`, only finitely many capped output orbits of action at least `T` have a rigid Floer pair of
pants, whether or not the rigid Floer pairs of pants are finite in number. -/
theorem finite_setOf_nonempty_rigidCappedPairOfPantsSpace_and_le_hamiltonianAction
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)) (T : ℝ) :
    {p₂ | (rigidCappedPairOfPantsSpace hσ hc hHs K J p₀ p₁ p₂).Nonempty ∧
      T ≤ CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂}.Finite :=
  (finite_setOf_nonempty_rigidCappedPairOfPantsFamilySpace_and_le_hamiltonianAction
    (K := fun _ : Unit ↦ K) (J := fun _ ↦ J) (C := {0}) hσ ha hc isOpen_univ isCompact_singleton
    (subset_univ _) (fun _ _ z hz x v ↦ (hK z hz x v).contMDiffAt_prod_prod_const) (fun _ _ ↦ hKH)
    hH hHs (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) fun _ h ↦ ⟨h.1.2, h.2⟩)
    (fun _ _ ↦ hJt) (fun _ _ ↦ hJe) hiso p₀ p₁ T).subset fun _ ⟨h, hT⟩ ↦
      ⟨nonempty_rigidCappedPairOfPantsFamilySpace_const h, hT⟩

/-- **The product of two capped orbits is a completed combination.** For capped input orbits `p_0`
and `p_1` and every `T`, only finitely many capped output orbits of action at least `T` have a
nonzero coefficient. -/
theorem pairOfPantsKernel_mem_novikovModule
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)) :
    pairOfPantsKernel hσ hc hHs K J p₀ p₁ ∈
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf)) :=
  mem_iff_finite_ge.2 fun T ↦
    (finite_setOf_nonempty_rigidCappedPairOfPantsSpace_and_le_hamiltonianAction hσ ha hc hK hKH hH
      hHs hJ hJt hJe hiso p₀ p₁ T).subset fun _ ⟨h, hT⟩ ↦
        ⟨nonempty_rigidCappedPairOfPantsSpace_of_pairOfPantsKernel_ne_zero h, hT⟩

variable [∀ q, Finite (contractiblePeriodicSolutions
  (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)]

/-- **The mod-two pair-of-pants product** of completed Floer chains in a closed connected symplectic
manifold, as a bilinear map over the Floer Novikov ring. The coefficient of the capped orbit `p_∞`
in `a ⋆ b` is the finite sum of `a(p_0) b(p_1)` times the number of rigid Floer pairs of pants along
which the cap of `p_∞` is glued from those of `p_0` and `p_1`
(`TauCeti.SmoothTwoForm.pairOfPantsProduct_apply_val`), read as `0` if there are infinitely many
(`TauCeti.SmoothTwoForm.pairOfPantsKernel`). It is the operation of the constant family over a point
(`TauCeti.SmoothTwoForm.pairOfPantsFamilyProduct`). There are finitely many contractible orbits
since they are isolated in a compact manifold; this is an instance argument, since the module
structures over the Novikov ring depend on it. -/
def pairOfPantsProduct :
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .zero))
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .one))
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .inf))
    -- As for `pairOfPantsFamilyProduct`, instance search does not find this instance.
    haveI := smulCommClass_self
      (NovikovRing (ZMod 2) (a.comp (sphericalClasses M 1).subtype)
        (c.comp (sphericalClasses M 1).subtype))
      (NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf)))
    NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)) →ₗ[
        NovikovRing (ZMod 2) (a.comp (sphericalClasses M 1).subtype)
          (c.comp (sphericalClasses M 1).subtype)]
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one)) →ₗ[
        NovikovRing (ZMod 2) (a.comp (sphericalClasses M 1).subtype)
          (c.comp (sphericalClasses M 1).subtype)]
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf)) :=
  pairOfPantsFamilyProduct (K := fun _ : Unit ↦ K) (J := fun _ ↦ J) (C := {0}) hσ ha hc
    isOpen_univ isCompact_singleton (subset_univ _)
    (fun _ _ z hz x v ↦ (hK z hz x v).contMDiffAt_prod_prod_const) (fun _ _ ↦ hKH) hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) fun _ h ↦ ⟨h.1.2, h.2⟩)
    (fun _ _ ↦ hJt) (fun _ _ ↦ hJe) hiso

/-- The pair-of-pants product is the operation (`TauCeti.SmoothTwoForm.pairOfPantsFamilyProduct`)
of the constant family of data over the point `0` of the space of parameters `Unit`. -/
theorem pairOfPantsProduct_eq_pairOfPantsFamilyProduct :
    pairOfPantsProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hiso =
      pairOfPantsFamilyProduct (K := fun _ : Unit ↦ K) (J := fun _ ↦ J) (C := {0}) hσ ha hc
        isOpen_univ isCompact_singleton (subset_univ _)
        (fun _ _ z hz x v ↦ (hK z hz x v).contMDiffAt_prod_prod_const) (fun _ _ ↦ hKH) hH hHs
        (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) fun _ h ↦ ⟨h.1.2, h.2⟩)
        (fun _ _ ↦ hJt) (fun _ _ ↦ hJe) hiso := by
  rw [pairOfPantsProduct]

/-- The pair-of-pants product is the kernel product (`TauCeti.NovikovModule.kernelProduct`) of its
coefficients, for any constant `C` in the action bound. -/
theorem pairOfPantsProduct_eq_kernelProduct {C : ℝ}
    (hn : ∀ p₀ p₁ p₂, pairOfPantsKernel hσ hc hHs K J p₀ p₁ p₂ ≠ 0 →
      CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
        CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
          CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + C)
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)))
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))) :
    pairOfPantsProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hiso f g =
      kernelProduct hn
        (pairOfPantsKernel_mem_novikovModule hσ ha hc hK hKH hH hHs hJ hJt hJe hiso) f g := by
  ext p
  rw [pairOfPantsProduct, pairOfPantsFamilyProduct_apply_val, pairOfPantsFamilyKernel_const,
    kernelProduct_apply_val]

/-- The coefficient of the capped orbit `p_∞` in the pair-of-pants product. The sum has finitely
many nonzero terms. -/
@[simp]
theorem pairOfPantsProduct_apply_val
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)))
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one)))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    (pairOfPantsProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hiso f g).val p₂ =
      ∑ᶠ p : CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .zero t)) ×
          CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .one t)),
        f.val p.1 * g.val p.2 * pairOfPantsKernel hσ hc hHs K J p.1 p.2 p₂ := by
  rw [pairOfPantsProduct, pairOfPantsFamilyProduct_apply_val, pairOfPantsFamilyKernel_const]

/-- **The product of two capped orbits.** The product of the capped orbits `p_0` and `p_1`, as
chains, has the coefficients `TauCeti.SmoothTwoForm.pairOfPantsKernel` of `p_0` and `p_1`. -/
@[simp]
theorem pairOfPantsProduct_ofFinsupp_single_val
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)) :
    (pairOfPantsProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hiso
      (ofFinsupp (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)) (Finsupp.single p₀ 1))
      (ofFinsupp (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))
        (Finsupp.single p₁ 1))).val =
      pairOfPantsKernel hσ hc hHs K J p₀ p₁ := by
  rw [pairOfPantsProduct, pairOfPantsFamilyProduct_ofFinsupp_single_val,
    pairOfPantsFamilyKernel_const]

/-- **The matrix of the pair-of-pants product.** Let `κ q y` be reference caps of the orbits `y` of
the `H_q`. In the product of the reference capped orbits `(y_0, κ_0)` and `(y_1, κ_1)`, the
coordinate at the output orbit `y_∞` is a Novikov series whose coefficient at `B` is the count
`TauCeti.SmoothTwoForm.pairOfPantsCount` in the class `-B` relative to the reference caps, modulo
two: the number of rigid Floer pairs of pants of this class, or `0` if there are infinitely many. -/
theorem coeff_coordinates_pairOfPantsProduct_basis
    (κ : ∀ q, ∀ y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      OrbitCapClass a c y)
    (y : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
    (B : SphericalPeriodGroup a c) :
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .zero))
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .one))
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .inf))
    (coordinates (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .inf)) (κ .inf)
      (pairOfPantsProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hiso
        (basis (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .zero)) (κ .zero) (y .zero))
        (basis (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .one)) (κ .one) (y .one)))
      (y .inf)).coeff B =
      pairOfPantsCount hσ hc hHs K J (fun q ↦ κ q (y q)) (-B) := by
  rw [pairOfPantsProduct_eq_pairOfPantsFamilyProduct, ← pairOfPantsFamilyCount_singleton hσ hc hHs
    _ _ (fun _ : Unit ↦ K) (fun _ ↦ J) Module.finrank_zero_of_subsingleton 0]
  exact coeff_coordinates_pairOfPantsFamilyProduct_basis hσ ha hc
    isOpen_univ isCompact_singleton (subset_univ _)
    (fun _ _ z hz x v ↦ (hK z hz x v).contMDiffAt_prod_prod_const) (fun _ _ ↦ hKH) hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) fun _ h ↦ ⟨h.1.2, h.2⟩)
    (fun _ _ ↦ hJt) (fun _ _ ↦ hJe) hiso κ y B

/-- **The product shifts the action filtration.** Suppose that the integrated curvature of `K` along
every map `S → M` is at least `-C`. The product of chains supported on capped orbits of action at
most `D₀` and `D₁` is supported on capped orbits of action at most `D₀ + D₁ + C`. -/
theorem pairOfPantsProduct_mem_potentialFiltration {C : ℝ}
    (hC : ∀ u : ℝ × ℝ → M, ContinuousOn u thricePuncturedSphereReal →
      -C ≤ ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z)) {D₀ D₁ : ℝ}
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero))}
    {g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))}
    (hf : f ∈ potentialFiltration (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)) D₀)
    (hg : g ∈ potentialFiltration (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one)) D₁) :
    pairOfPantsProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hiso f g ∈
      potentialFiltration (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf))
        (D₀ + D₁ + C) := by
  rw [pairOfPantsProduct_eq_pairOfPantsFamilyProduct]
  exact pairOfPantsFamilyProduct_mem_potentialFiltration hσ ha hc
    isOpen_univ isCompact_singleton (subset_univ _)
    (fun _ _ z hz x v ↦ (hK z hz x v).contMDiffAt_prod_prod_const) (fun _ _ ↦ hKH) hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) fun _ h ↦ ⟨h.1.2, h.2⟩)
    (fun _ _ ↦ hJt) (fun _ _ ↦ hJe) hiso
    (fun _ _ ↦ hC) hf hg

/-- **The product adds cochain degrees.** Let the capped orbits be graded by the cochain degree
`n - μ`, where `2n` is the dimension of the manifold. The product of chains of degrees `i` and `j`
has degree `i + j`. -/
theorem pairOfPantsProduct_mem_gradeBy {i j : ℤ}
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero))}
    {g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))}
    (hf : f ∈ gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero))
      (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p) i)
    (hg : g ∈ gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))
      (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p)
      j) :
    pairOfPantsProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hiso f g ∈
      gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf))
        (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p)
        (i + j) := by
  rw [pairOfPantsProduct_eq_pairOfPantsFamilyProduct,
    show i + j = i + j - Module.finrank ℝ Unit by simp [Module.finrank_zero_of_subsingleton]]
  exact pairOfPantsFamilyProduct_mem_gradeBy hσ ha hc
    isOpen_univ isCompact_singleton (subset_univ _)
    (fun _ _ z hz x v ↦ (hK z hz x v).contMDiffAt_prod_prod_const) (fun _ _ ↦ hKH) hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) fun _ h ↦ ⟨h.1.2, h.2⟩)
    (fun _ _ ↦ hJt) (fun _ _ ↦ hJe) hiso hf hg

/-- The pair-of-pants product is jointly continuous for the topologies given by the action
filtrations. -/
theorem continuous_pairOfPantsProduct : Continuous fun p :
    NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)) ×
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one)) ↦
        pairOfPantsProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hiso p.1 p.2 := by
  rw [pairOfPantsProduct_eq_pairOfPantsFamilyProduct]
  exact continuous_pairOfPantsFamilyProduct hσ ha hc
    isOpen_univ isCompact_singleton (subset_univ _)
    (fun _ _ z hz x v ↦ (hK z hz x v).contMDiffAt_prod_prod_const) (fun _ _ ↦ hKH) hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) fun _ h ↦ ⟨h.1.2, h.2⟩)
    (fun _ _ ↦ hJt) (fun _ _ ↦ hJe) hiso

end Datum

/-- **The operation over a point.** Over a point `p` of a zero-dimensional space of parameters, the
operation of a family is the pair-of-pants product for the data `K_p`, `J_p`. -/
theorem pairOfPantsFamilyProduct_singleton
    [∀ q, Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {O : Set P} {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hP : Module.finrank ℝ P = 0) {p : P} (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hO : IsOpen O) (hC : IsCompact {p}) (hCO : {p} ⊆ O)
    (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x))
    (hKH : ∀ p' ∈ ({p} : Set P), ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p' w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
      (({p} ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJt : ∀ p' ∈ ({p} : Set P), ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J p' z x))
    (hJe : ∀ p' ∈ ({p} : Set P), ∀ q s t x, T₀ ≤ s → J p' (positiveEndChart q (s, t)) x = Jq q t x)
    (hiso : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ z in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
        y' 0 = z → y' = y)
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)))
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))) :
    pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hiso f g =
      pairOfPantsProduct (K := K p) (J := J p) hσ ha hc
        (fun z hz x v ↦ by
          simpa only [uncurry_def] using
            (hK p (hCO rfl) z hz x v).contMDiffAt_prod_prod_slice_right)
        (hKH p rfl)
        hH hHs (fun α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α)
          (S := thricePuncturedSphereReal ×ˢ (extChartAt I α).target) fun _ h ↦ ⟨⟨rfl, h.1⟩, h.2⟩)
        (hJt p rfl) (hJe p rfl) hiso f g := by
  ext p₂
  rw [pairOfPantsFamilyProduct_apply_val, pairOfPantsProduct_apply_val,
    pairOfPantsFamilyKernel_singleton hσ hc hHs K J hP p]

end Product

end TauCeti.SmoothTwoForm
