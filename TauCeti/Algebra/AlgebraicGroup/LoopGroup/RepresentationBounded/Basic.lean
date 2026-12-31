/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
public import TauCeti.RingTheory.LaurentSeries.Lattice
import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Trivial

/-!
# Loops with bounded poles in a representation

Let `G = Spec H` be an affine group over `k` and `V` a representation of `G`, that is, a right
`H`-comodule. A loop `g ∈ G(R⸨t⸩)` acts on `V ⊗ R⸨t⸩`. If `V` has a finite basis, then `g` maps the
standard lattice `V ⊗ R⟦t⟧` into `tᵃ (V ⊗ R⟦t⟧)` exactly when the entries of its matrix lie in
`tᵃ R⟦t⟧`. These entries are the values of `g` at matrix coefficients of `V`. We take the condition
that `g` maps all matrix coefficients of `V` into `tᵃ R⟦t⟧` as the definition of the set
`representationBoundedLoops k H V R a`. It makes sense for every representation, without a basis
and without a finiteness condition.

Positive loops have the bound `0` on every representation, and the bound `a` is invariant under
multiplication by positive loops on the right. If `V` is projective over `k`, then the bounds add up
for products of loops, so that the bound `a` is also invariant under multiplication by positive
loops on the left. If `V` is finite and projective, the bound of `g` on the dual representation is
the bound of `g⁻¹` on `V`. The image of a loop `g` of a diagonalizable group `D(X)` under a
homomorphism `D(X) → G` has the bound `a` if `g(x) ∈ tᵃ R⟦t⟧` for all weights `x` of `V`; the
converse holds if `k` is a field. In particular the loop `t^ψ` of a cocharacter has the bound `a` if
`a ≤ ⟨x, ψ⟩` for all weights `x` of `V`; here the converse holds if `V` is projective and `k → R` is
injective.

For a fixed loop `g` over `R` the bound is a closed condition: there is an ideal of `R` such that
the image of `g` over an `R`-algebra has the bound exactly when the ideal maps to zero.

The sets here differ from the sets `poleBoundedLoops` of
`TauCeti.Algebra.AlgebraicGroup.LoopGroup.PoleBounded.Basic`, which bound the values of `g` and
`g⁻¹` by one level on a family of functions on `G`, usually generators of `H`.

## Main definitions

* `TauCeti.HopfAlgebra.representationBoundedLoops k H V R a`: the loops over `R` that map the matrix
  coefficients of `V` into `tᵃ R⟦t⟧`.

## Main results

* `TauCeti.HopfAlgebra.mem_representationBoundedLoops_iff_toMatrix`: the description by the matrix
  of the loop in a finite basis of `V`.
* `TauCeti.HopfAlgebra.mul_mem_representationBoundedLoops`: the bounds of a product add up, for
  projective `V`.
* `TauCeti.HopfAlgebra.mapValue_ofPowerSeriesAlg_mul_mem_representationBoundedLoops_iff` and
  `TauCeti.HopfAlgebra.mul_mapValue_ofPowerSeriesAlg_mem_representationBoundedLoops_iff`:
  invariance under positive loops, on the left for projective `V`.
* `TauCeti.HopfAlgebra.exists_ideal_forall_mapValue_mem_representationBoundedLoops_iff`: the bound
  is a closed condition.
* `TauCeti.HopfAlgebra.mem_representationBoundedLoops_dual_iff`: the bound on the dual of a
  finite projective `V`.
* `TauCeti.HopfAlgebra.mem_representationBoundedLoops_iff_of_coact_eq`: the bound on a
  representation of rank one is a bound on the value at its character.
* `TauCeti.HopfAlgebra.mapDomain_mem_representationBoundedLoops_iff`: the bound of a loop in a
  diagonalizable subgroup, over a field.
* `TauCeti.HopfAlgebra.mul_loopPoint_apply_matrixCoefficient_of_mem_weightSpace`: the matrix
  coefficients of `g t^ψ` at weight vectors.
* `TauCeti.HopfAlgebra.loopPoint_mem_representationBoundedLoops_iff`: the bound of `t^ψ`, for
  projective `V` and injective `k → R`.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, §4.2, where loops are bounded in this way on the
  Weyl modules of a reductive group.
-/

public section

open TauCeti.Comodule TauCeti.LaurentSeries TauCeti.Cocharacter TensorProduct WithConv
open scoped LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

universe u v w x

variable (k : Type u) [CommRing k] (H : Type v) [CommRing H] [_root_.HopfAlgebra k H]
  (V : Type w) [AddCommGroup V] [Module k V] [Comodule k H V] (R : Type x) [CommRing R]
  [Algebra k R]

/-- The loops `g ∈ G(R⸨t⸩)` with bound `a` on the representation `V` of `G = Spec H`: those which
map every matrix coefficient of `V` into `tᵃ R⟦t⟧`. If `V` has a finite basis, this says that `g`
maps `V ⊗ R⟦t⟧` into `tᵃ (V ⊗ R⟦t⟧)`. -/
def representationBoundedLoops (a : ℤ) : Set (WithConv (H →ₐ[k] R⸨X⸩)) :=
  {g | ∀ (φ : Module.Dual k V) (v : V), g.ofConv (matrixCoefficient φ v) ∈ lattice k R a}

variable {k H V R}

/-- A loop has the bound `a` on `V` when it maps every matrix coefficient of `V` into `tᵃ R⟦t⟧`. -/
theorem mem_representationBoundedLoops_iff {a : ℤ} {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    g ∈ representationBoundedLoops k H V R a ↔
      ∀ (φ : Module.Dual k V) (v : V), g.ofConv (matrixCoefficient φ v) ∈ lattice k R a :=
  Iff.rfl

/-- A loop has the bound `a` on `V` when it maps the span of the matrix coefficients of `V` into
`tᵃ R⟦t⟧`. -/
theorem mem_representationBoundedLoops_iff_matrixCoefficientSubmodule_le {a : ℤ}
    {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    g ∈ representationBoundedLoops k H V R a ↔
      matrixCoefficientSubmodule (R := k) (C := H) (M := V) ≤
        (lattice k R a).comap g.ofConv.toLinearMap :=
  (matrixCoefficientSubmodule_le_iff (P := (lattice k R a).comap g.ofConv.toLinearMap)).symm

/-- **The bound in terms of matrices.** Let `V` have a finite basis. A loop `g` has the bound `a` on
`V` exactly when the entries of the matrix of `g` on `V ⊗ R⸨t⸩` lie in `tᵃ R⟦t⟧`. -/
theorem mem_representationBoundedLoops_iff_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k V) {a : ℤ} {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    g ∈ representationBoundedLoops k H V R a ↔ ∀ i j,
      LinearMap.toMatrix (b.baseChange R⸨X⸩) (b.baseChange R⸨X⸩) (endOfPoint V g.ofConv) i j ∈
        lattice k R a := by
  simp_rw [toMatrix_endOfPoint, Matrix.map_apply]
  refine ⟨fun h i j ↦ by rw [coefficientMatrix_apply]; exact h _ _, fun h ↦ ?_⟩
  exact mem_representationBoundedLoops_iff_matrixCoefficientSubmodule_le.mpr
    (b.matrixCoefficientSubmodule_le_of_coefficientMatrix_mem h)

variable (k H V R) in
/-- A larger exponent is a stronger bound. -/
theorem representationBoundedLoops_antitone : Antitone (representationBoundedLoops k H V R) :=
  fun _ _ h _ hg ↦ mem_representationBoundedLoops_iff.mpr fun φ v ↦
    lattice_antitone h (mem_representationBoundedLoops_iff.mp hg φ v)

section MapValue

variable {S : Type*} [CommRing S] [Algebra k S]

/-- The image of a loop `g` over `R` under `f : R → S` has the bound `a` exactly when `f` kills the
coefficients of degree less than `a` of the values of `g` at matrix coefficients. -/
theorem mapValue_mapAlgHom_mem_representationBoundedLoops_iff (f : R →ₐ[k] S) {a : ℤ}
    {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    AlgHom.mapValue (HahnSeries.mapAlgHom f) g ∈ representationBoundedLoops k H V S a ↔
      ∀ (φ : Module.Dual k V) (v : V), ∀ n < a,
        f ((g.ofConv (matrixCoefficient φ v)).coeff n) = 0 := by
  simp [mem_representationBoundedLoops_iff, AlgHom.mapValue_apply, mem_lattice_iff]

/-- Homomorphisms `R → S` preserve the bound. -/
theorem mapValue_mapAlgHom_mem_representationBoundedLoops (f : R →ₐ[k] S) {a : ℤ}
    {g : WithConv (H →ₐ[k] R⸨X⸩)} (hg : g ∈ representationBoundedLoops k H V R a) :
    AlgHom.mapValue (HahnSeries.mapAlgHom f) g ∈ representationBoundedLoops k H V S a :=
  (mapValue_mapAlgHom_mem_representationBoundedLoops_iff f).mpr fun φ v n hn ↦ by
    rw [mem_lattice_iff.mp (mem_representationBoundedLoops_iff.mp hg φ v) n hn, map_zero]

/-- Jointly injective families of homomorphisms `R → S i` detect the bound. -/
theorem mem_representationBoundedLoops_of_forall_mapValue {ι : Type*} {S : ι → Type*}
    [∀ i, CommRing (S i)] [∀ i, Algebra k (S i)] (f : ∀ i, R →ₐ[k] S i)
    (hf : ∀ r, (∀ i, f i r = 0) → r = 0) {a : ℤ} {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : ∀ i, AlgHom.mapValue (HahnSeries.mapAlgHom (f i)) g ∈
      representationBoundedLoops k H V (S i) a) :
    g ∈ representationBoundedLoops k H V R a :=
  mem_representationBoundedLoops_iff.mpr fun φ v ↦ mem_lattice_iff.mpr fun n hn ↦ hf _ fun i ↦
    (mapValue_mapAlgHom_mem_representationBoundedLoops_iff (f i)).mp (hg i) φ v n hn

/-- Injective homomorphisms `R → S` detect the bound. -/
theorem mapValue_mapAlgHom_mem_representationBoundedLoops_iff_of_injective {f : R →ₐ[k] S}
    (hf : Function.Injective f) {a : ℤ} {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    AlgHom.mapValue (HahnSeries.mapAlgHom f) g ∈ representationBoundedLoops k H V S a ↔
      g ∈ representationBoundedLoops k H V R a := by
  simp_rw [mapValue_mapAlgHom_mem_representationBoundedLoops_iff, map_eq_zero_iff f hf,
    mem_representationBoundedLoops_iff, mem_lattice_iff]

variable (V) in
/-- **The bound is a closed condition.** For a loop `g` over `R` there is an ideal of `R` such that
the image of `g` over an algebra `S` in the universe of `R` has the bound `a` exactly when `R → S`
kills this ideal. -/
theorem exists_ideal_forall_mapValue_mem_representationBoundedLoops_iff
    (g : WithConv (H →ₐ[k] R⸨X⸩)) (a : ℤ) :
    ∃ I : Ideal R, ∀ (S : Type x) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
      AlgHom.mapValue (HahnSeries.mapAlgHom f) g ∈ representationBoundedLoops k H V S a ↔
        ∀ r ∈ I, f r = 0 := by
  refine ⟨Ideal.span {r | ∃ (φ : Module.Dual k V) (v : V), ∃ n < a,
    (g.ofConv (matrixCoefficient φ v)).coeff n = r}, fun S _ _ f ↦ ?_⟩
  rw [mapValue_mapAlgHom_mem_representationBoundedLoops_iff]
  refine ⟨fun h r hr ↦ ?_, fun h φ v n hn ↦ h _ (Ideal.subset_span ⟨φ, v, n, hn, rfl⟩)⟩
  rw [← RingHom.coe_coe f, ← RingHom.mem_ker]
  refine Ideal.span_le.mpr ?_ hr
  rintro _ ⟨φ, v, n, hn, rfl⟩
  exact RingHom.mem_ker.mpr (h φ v n hn)

end MapValue

/-- **The bounds of a product add up.** If `g` has the bound `a` and `h` the bound `b` on a
projective representation `V`, then `g * h` has the bound `a + b`. -/
theorem mul_mem_representationBoundedLoops [Module.Projective k V] {a b : ℤ}
    {g h : WithConv (H →ₐ[k] R⸨X⸩)} (hg : g ∈ representationBoundedLoops k H V R a)
    (hh : h ∈ representationBoundedLoops k H V R b) :
    g * h ∈ representationBoundedLoops k H V R (a + b) := by
  rw [mem_representationBoundedLoops_iff] at hg ⊢
  intro φ v
  -- The coaction of `v` is a sum of tensors `w ⊗ c` with `c` in the span of the coefficients.
  obtain ⟨z, hz⟩ := coact_mem_range_lTensor_matrixCoefficientSubmodule (R := k) (C := H) v
  rw [mem_representationBoundedLoops_iff_matrixCoefficientSubmodule_le] at hh
  rw [AlgHom.convMul_apply, comul_matrixCoefficient, ← hz]
  clear hz
  induction z with
  | add x y hx hy => simpa only [map_add] using add_mem hx hy
  | tmul w c =>
    have hc : h.ofConv c ∈ lattice k R b := hh c.property
    simpa using mul_mem_lattice (hg φ w) hc

/-- A positive loop maps all of `H` to `R⟦t⟧`. -/
private theorem ofConv_mapValue_ofPowerSeriesAlg_mem_lattice_zero (p : WithConv (H →ₐ[k] R⟦X⟧))
    (c : H) : (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p).ofConv c ∈ lattice k R 0 :=
  mem_lattice_iff.mpr (mem_range_mapValue_ofPowerSeriesAlg_iff.mp ⟨p, rfl⟩ c)

/-- A positive loop has the bound `0` on every representation. -/
theorem mapValue_ofPowerSeriesAlg_mem_representationBoundedLoops (p : WithConv (H →ₐ[k] R⟦X⟧)) :
    AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p ∈
      representationBoundedLoops k H V R 0 :=
  mem_representationBoundedLoops_iff.mpr fun _ _ ↦
    ofConv_mapValue_ofPowerSeriesAlg_mem_lattice_zero p _

/-- The bounds on a projective representation `V` are invariant under multiplication by a positive
loop on the left. -/
@[simp↓]
theorem mapValue_ofPowerSeriesAlg_mul_mem_representationBoundedLoops_iff [Module.Projective k V]
    {a : ℤ} (p : WithConv (H →ₐ[k] R⟦X⟧)) {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p * g ∈
        representationBoundedLoops k H V R a ↔ g ∈ representationBoundedLoops k H V R a := by
  have key (q : WithConv (H →ₐ[k] R⟦X⟧)) {g : WithConv (H →ₐ[k] R⸨X⸩)}
      (hg : g ∈ representationBoundedLoops k H V R a) :
      AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) q * g ∈
        representationBoundedLoops k H V R a :=
    zero_add a ▸ mul_mem_representationBoundedLoops
      (mapValue_ofPowerSeriesAlg_mem_representationBoundedLoops q) hg
  exact ⟨fun h ↦ by simpa only [map_inv, inv_mul_cancel_left] using key p⁻¹ h, key p⟩

/-- The bounds are invariant under multiplication by a positive loop `p` on the right. In contrast
to multiplication on the left, this holds for every `V`, because `p` maps all of `H` to `R⟦t⟧`. -/
@[simp↓]
theorem mul_mapValue_ofPowerSeriesAlg_mem_representationBoundedLoops_iff
    {a : ℤ} (p : WithConv (H →ₐ[k] R⟦X⟧)) {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    g * AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p ∈
        representationBoundedLoops k H V R a ↔ g ∈ representationBoundedLoops k H V R a := by
  have key (q : WithConv (H →ₐ[k] R⟦X⟧)) {g : WithConv (H →ₐ[k] R⸨X⸩)}
      (hg : g ∈ representationBoundedLoops k H V R a) :
      g * AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) q ∈
        representationBoundedLoops k H V R a := by
    rw [mem_representationBoundedLoops_iff] at hg ⊢
    intro φ v
    rw [AlgHom.convMul_apply, comul_matrixCoefficient]
    induction coact (R := k) (C := H) v with
    | add x y hx hy => simpa only [map_add] using add_mem hx hy
    | tmul w c =>
      simpa using mul_mem_lattice (hg φ w) (ofConv_mapValue_ofPowerSeriesAlg_mem_lattice_zero q c)
  exact ⟨fun h ↦ by simpa only [map_inv, mul_inv_cancel_right] using key p⁻¹ h, key p⟩

attribute [local instance] Comodule.dual in
/-- **The bound on the dual.** A loop `g` has the bound `a` on the dual of `V` exactly when `g⁻¹`
has the bound `a` on `V`, for a finite projective representation `V`. -/
@[simp]
theorem mem_representationBoundedLoops_dual_iff [Module.Finite k V] [Module.Projective k V] {a : ℤ}
    {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    g ∈ representationBoundedLoops k H (Module.Dual k V) R a ↔
      g⁻¹ ∈ representationBoundedLoops k H V R a := by
  simp_rw [mem_representationBoundedLoops_iff, WithConv.algHom_inv_apply,
    ← matrixCoefficient_dual_eval]
  refine ⟨fun h φ v ↦ h _ _, fun h Φ φ ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (Module.evalEquiv k V).surjective Φ
  exact h φ v

/-- **The bound on a representation of rank one.** Let `G` act on `k` through the function `c ∈ H`,
so that the coaction is `v ↦ v ⊗ c`; this includes `Comodule.groupLike` for a character of `G`. A
loop `g` has the bound `a` on this representation exactly when `g(c)` lies in `tᵃ R⟦t⟧`. -/
theorem mem_representationBoundedLoops_iff_of_coact_eq [Comodule k H k] {c : H}
    (hc : ∀ v : k, coact (R := k) (C := H) v = v ⊗ₜ[k] c) {a : ℤ} {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    g ∈ representationBoundedLoops k H k R a ↔ g.ofConv c ∈ lattice k R a := by
  refine ⟨fun hg ↦ by simpa [matrixCoefficient_def, hc] using hg LinearMap.id 1, fun hg ↦ ?_⟩
  exact mem_representationBoundedLoops_iff_matrixCoefficientSubmodule_le.2 <|
    (matrixCoefficientSubmodule_le_span_singleton_of_coact_eq c hc).trans <|
      (Submodule.span_singleton_le_iff_mem _ _).2 hg

/-! ### Loops in a diagonalizable subgroup -/

section Weight

variable {X : Type*} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X}

/-- The image under `D(X) → G` of a loop `g` of `D(X)` takes a matrix coefficient of a vector `v` of
weight `x` to `φ(v) g(x)`. -/
theorem mapDomain_apply_matrixCoefficient_of_mem_weightSpace {x : X} {v : V}
    (hv : v ∈ DiagonalizableGroup.weightSpace V π.toCoalgHom x) (φ : Module.Dual k V)
    (g : WithConv (MonoidAlgebra k X →ₐ[k] R⸨X⸩)) :
    (BialgHom.mapDomain π g).ofConv (matrixCoefficient φ v) =
      φ v • g.ofConv (MonoidAlgebra.single x 1) := by
  have h := DiagonalizableGroup.map_matrixCoefficient_of_mem_weightSpace π.toCoalgHom hv φ
  rw [BialgHom.toCoalgHom_apply] at h
  rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom, h,
    map_smul]

/-- **Multiplication by `t^ψ` on the right, on matrix coefficients.** The value of `g t^ψ` at a
matrix coefficient of a vector `v` of weight `x` is `t^⟨x, ψ⟩` times the value of `g`. -/
theorem mul_loopPoint_apply_matrixCoefficient_of_mem_weightSpace {x : X} {v : V}
    (hv : v ∈ DiagonalizableGroup.weightSpace V π.toCoalgHom x) (ψ : X →* Multiplicative ℤ)
    (φ : Module.Dual k V) (g : WithConv (H →ₐ[k] R⸨X⸩)) :
    (g * loopPoint R (π.cocharacter ψ)).ofConv (matrixCoefficient φ v) =
      HahnSeries.single (DiagonalizableGroup.pairing x ψ) 1 * g.ofConv (matrixCoefficient φ v) := by
  -- The loop `t^ψ` multiplies `v` by `t^⟨x, ψ⟩`.
  have hψ : endOfPoint V (loopPoint R (π.cocharacter ψ)).ofConv (1 ⊗ₜ[k] v) =
      HahnSeries.single (DiagonalizableGroup.pairing x ψ) 1 ⊗ₜ[k] v := by
    rw [← BialgHom.mapDomain_loopPoint_cocharacter_id, BialgHom.mapDomain_apply, ofConv_toConv]
    simpa [DiagonalizableGroup.loopPoint_apply_single] using
      DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace V π
        (loopPoint R ((BialgHom.id k (MonoidAlgebra k X)).cocharacter ψ)).ofConv 1 hv
  -- Compare the evaluations of `φ` at `(g t^ψ) v = g (t^ψ v)`.
  have h := baseChangeEvaluation_endOfPoint_tmul (g * loopPoint R (π.cocharacter ψ)).ofConv
    (1 : R⸨X⸩) 1 φ v
  rw [endOfPoint_convMul, LinearMap.comp_apply, hψ, baseChangeEvaluation_endOfPoint_tmul] at h
  simpa using h.symm

/-- The value of the loop `t^ψ` at a matrix coefficient of a vector `v` of weight `x` is
`φ(v) t^⟨x, ψ⟩`. -/
theorem loopPoint_apply_matrixCoefficient_of_mem_weightSpace {x : X} {v : V}
    (hv : v ∈ DiagonalizableGroup.weightSpace V π.toCoalgHom x) (ψ : X →* Multiplicative ℤ)
    (φ : Module.Dual k V) :
    (loopPoint R (π.cocharacter ψ)).ofConv (matrixCoefficient φ v) =
      HahnSeries.single (DiagonalizableGroup.pairing x ψ) (algebraMap k R (φ v)) := by
  rw [← BialgHom.mapDomain_loopPoint_cocharacter_id,
    mapDomain_apply_matrixCoefficient_of_mem_weightSpace hv,
    DiagonalizableGroup.loopPoint_apply_single, Algebra.smul_def, HahnSeries.algebraMap_apply,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-- **Loops in a diagonalizable subgroup.** If a loop `g` of `D(X)` has the value `g(x) ∈ tᵃ R⟦t⟧`
at all weights `x` of `V`, then its image under `D(X) → G` has the bound `a` on `V`. -/
theorem mapDomain_mem_representationBoundedLoops {a : ℤ}
    {g : WithConv (MonoidAlgebra k X →ₐ[k] R⸨X⸩)}
    (h : ∀ x, DiagonalizableGroup.weightSpace V π.toCoalgHom x ≠ ⊥ →
      g.ofConv (MonoidAlgebra.single x 1) ∈ lattice k R a) :
    BialgHom.mapDomain π g ∈ representationBoundedLoops k H V R a := by
  refine mem_representationBoundedLoops_iff.mpr fun φ v ↦ ?_
  have hle : Submodule.span k ((fun x ↦ MonoidAlgebra.single x (1 : k)) ''
      {x | DiagonalizableGroup.weightSpace V π.toCoalgHom x ≠ ⊥}) ≤
        (lattice k R a).comap g.ofConv.toLinearMap :=
    Submodule.span_le.mpr (Set.forall_mem_image.mpr h)
  rw [BialgHom.mapDomain_apply, ofConv_toConv]
  exact hle (DiagonalizableGroup.map_matrixCoefficient_mem_span_single π.toCoalgHom φ v)

/-- **The bound of a loop in a diagonalizable subgroup.** Let `V` be a representation over a field.
The image under `D(X) → G` of a loop `g` of `D(X)` has the bound `a` on `V` exactly when
`g(x) ∈ tᵃ R⟦t⟧` for all weights `x` of `V`. -/
theorem mapDomain_mem_representationBoundedLoops_iff {k : Type u} [Field k] {H : Type v}
    [CommRing H] [_root_.HopfAlgebra k H] {V : Type w} [AddCommGroup V] [Module k V]
    [Comodule k H V] {R : Type x} [CommRing R] [Algebra k R] {π : H →ₐc[k] MonoidAlgebra k X}
    {a : ℤ} {g : WithConv (MonoidAlgebra k X →ₐ[k] R⸨X⸩)} :
    BialgHom.mapDomain π g ∈ representationBoundedLoops k H V R a ↔
      ∀ x, DiagonalizableGroup.weightSpace V π.toCoalgHom x ≠ ⊥ →
        g.ofConv (MonoidAlgebra.single x 1) ∈ lattice k R a := by
  refine ⟨fun h x hx ↦ ?_, mapDomain_mem_representationBoundedLoops⟩
  obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).mp hx
  obtain ⟨φ, hφv⟩ := Module.Projective.exists_dual_ne_zero k hv₀
  have h := mem_representationBoundedLoops_iff.mp h φ v
  rwa [mapDomain_apply_matrixCoefficient_of_mem_weightSpace hv, Submodule.smul_mem_iff _ hφv] at h

/-- If `a ≤ ⟨x, ψ⟩` for all weights `x` of `V`, then the loop `t^ψ` has the bound `a` on `V`. -/
theorem loopPoint_mem_representationBoundedLoops {ψ : X →* Multiplicative ℤ} {a : ℤ}
    (h : ∀ x, DiagonalizableGroup.weightSpace V π.toCoalgHom x ≠ ⊥ →
      a ≤ DiagonalizableGroup.pairing x ψ) :
    loopPoint R (π.cocharacter ψ) ∈ representationBoundedLoops k H V R a := by
  rw [← BialgHom.mapDomain_loopPoint_cocharacter_id]
  refine mapDomain_mem_representationBoundedLoops fun x hx ↦ ?_
  rw [DiagonalizableGroup.loopPoint_apply_single]
  exact single_mem_lattice (h x hx) _

/-- **The bound of the loop of a cocharacter.** Let `V` be projective and `k → R` injective, for
instance `k` a field and `R` nonzero. The loop `t^ψ` has the bound `a` on `V` exactly when
`a ≤ ⟨x, ψ⟩` for all weights `x` of `V`. -/
theorem loopPoint_mem_representationBoundedLoops_iff [Module.Projective k V] [FaithfulSMul k R]
    {ψ : X →* Multiplicative ℤ} {a : ℤ} :
    loopPoint R (π.cocharacter ψ) ∈ representationBoundedLoops k H V R a ↔
      ∀ x, DiagonalizableGroup.weightSpace V π.toCoalgHom x ≠ ⊥ →
        a ≤ DiagonalizableGroup.pairing x ψ := by
  refine ⟨fun h x hx ↦ ?_, loopPoint_mem_representationBoundedLoops⟩
  obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).mp hx
  obtain ⟨φ, hφv⟩ := Module.Projective.exists_dual_ne_zero k hv₀
  have := mem_representationBoundedLoops_iff.mp h φ v
  rw [loopPoint_apply_matrixCoefficient_of_mem_weightSpace hv, single_mem_lattice_iff] at this
  exact this.resolve_left
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k R)).mpr hφv)

end Weight

end TauCeti.HopfAlgebra
