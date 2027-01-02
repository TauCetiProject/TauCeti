/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Bundle.Basic
public import TauCeti.Analysis.PDE.YangMills.Rough.GaugeAction
import TauCeti.Analysis.PDE.YangMills.StructureGroup.MatrixInclusion
import TauCeti.MeasureTheory.Function.Gluing

/-!
# Connections on rough principal bundles and their curvature

Let `S` be a compact matrix structure group with group `G` and Lie algebra `𝔤`, let `X` be an open
subset of a real inner product space `E` of finite dimension `d`, and let `P` be a rough bundle on
`X` with cover `(U i)` and transition maps `O i j` (`ClosedSubgroup.RoughBundle`). A connection of
class `W^{1,d/2}_loc` on `P` is a family of local potentials
`A i ∈ W^{1,d/2}_loc(U i; 𝔤 ⊗ E*)` related by the gauge transformations

`A i = O i j · A j = Ad(O i j) (A j) - (O i j);x` almost everywhere on `U i ∩ U j`.

Its curvature is the family of the weak curvatures `F i = dA i + ½[A i ∧ A i]`. For `d ≥ 3` these
are related by `F i = Ad(O i j) (F j)`, and as `Ad` is isometric the functions `|F i|` agree on the
overlaps. They glue to one function `|F|` on `X`, the curvature norm of the connection, which lies
in `L^{d/2}_loc(X)`. Here `|F|² = ∑_{j<k} |F_{jk}|²`, that is half the Hilbert–Schmidt energy, as in
`TauCeti.CompactMatrixStructureGroup.energy`.

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.ConnectionOn`: connections of class `W^{1,d/2}_loc` on a
  rough bundle.
* `TauCeti.CompactMatrixStructureGroup.ConnectionOn.ae_curvature_eq`: `F i = Ad(O i j) (F j)`.
* `TauCeti.CompactMatrixStructureGroup.ConnectionOn.curvatureNorm`: the function `|F|` on `X`, with
  its characterization `ae_curvatureNorm_eq` and `ae_eq_curvatureNorm`, and
  `ae_curvatureNorm_nonneg` and `memLpLoc_curvatureNorm`.
* `TauCeti.CompactMatrixStructureGroup.ConnectionOn.exists_forall_hasCurvatureOn`: for a commutative
  structure group, one two-form is the curvature of every local potential.
* `TauCeti.CompactMatrixStructureGroup.ConnectionOn.refine`,
  `TauCeti.CompactMatrixStructureGroup.ConnectionOn.restrict`: refinement and restriction.
* `TauCeti.CompactMatrixStructureGroup.ConnectionOn.ofContDiffOn`: smooth connections on smooth
  bundles.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace ClosedSubgroup
open scoped ENNReal

namespace TauCeti.CompactMatrixStructureGroup

universe w w'

variable {n E : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] {X Y : Opens E}
  {μ : Measure E}

/-- A **rough connection** on the rough bundle `P`: potentials `A i` of class `W^{1,d/2}_loc` on the
members of the cover of `P`, with values in the Lie algebra of `S`, related on the overlaps by the
gauge transformations `A i = O i j · A j`. -/
structure ConnectionOn (P : RoughBundle.{w} S.group X μ) where
  /-- The local potentials `A i`, meaningful on `P.cover i`. -/
  potential : P.ι → E → E →L[ℝ] S.NormedLieAlgebra
  /-- The local potentials are of class `W^{1,d/2}_loc`. -/
  isRoughPotential (i : P.ι) : S.IsRoughPotential (P.cover i) (potential i) μ
  /-- `A i = O i j · A j` on the overlaps. -/
  isGaugeTransformOn (i j : P.ι) : S.IsGaugeTransformOn (P.cover i ⊓ P.cover j)
    (P.transition i j) (potential j) (potential i) μ

namespace ConnectionOn

variable {S} {P : RoughBundle.{w} S.group X μ}

/-! ### Refinement, restriction and smooth connections -/

/-- The connection on a refinement of the cover, or of its trace on a smaller open set, with the
restricted potentials. -/
@[expose, simps]
def refine (D : S.ConnectionOn P) {κ : Type w'} (r : κ → P.ι) (W : κ → Opens E)
    (hW : ∀ k, W k ≤ P.cover (r k)) (hY : ⨆ k, W k = Y) : S.ConnectionOn (P.refine r W hW hY) where
  potential k := D.potential (r k)
  isRoughPotential k := (D.isRoughPotential (r k)).mono (hW k)
  isGaugeTransformOn k l := (D.isGaugeTransformOn (r k) (r l)).mono (inf_le_inf (hW k) (hW l))

/-- **Restriction** of a rough connection to a smaller open set. -/
@[expose, simps! potential]
def restrict (D : S.ConnectionOn P) (hY : Y ≤ X) : S.ConnectionOn (P.restrict hY) :=
  D.refine id (fun i => P.cover i ⊓ Y) (fun _ => inf_le_left) (P.restrict hY).iSup_cover

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

section Smooth

open scoped Matrix.Norms.Frobenius Ring

/-- **Smooth connections on smooth bundles are rough connections.** Let the transition maps `O i j`
of `P` be `C¹` on the overlaps, for instance those of `ClosedSubgroup.RoughBundle.ofContDiffOn`.
Then `C¹` potentials `A i` on the members of the cover, with
`A i = O i j (A j) (O i j)⁻¹ - (O i j);x` at every point of the overlaps, define a rough
connection. -/
@[expose, simps]
def ofContDiffOn (hO : ∀ i j, ContDiffOn ℝ 1 (P.transition i j) (P.cover i ⊓ P.cover j : Opens E))
    (A : P.ι → E → E →L[ℝ] S.NormedLieAlgebra) (hA : ∀ i, ContDiffOn ℝ 1 (A i) (P.cover i))
    (hgauge : ∀ i j x, x ∈ P.cover i → x ∈ P.cover j → ∀ v, (A i x v : Matrix n n ℂ) =
      P.transition i j x * (A j x v : Matrix n n ℂ) * (P.transition i j x)⁻¹ʳ -
        rightMaurerCartan ℝ (P.transition i j) x v) :
    S.ConnectionOn P where
  potential := A
  isRoughPotential i := (hA i).isRoughPotential
  isGaugeTransformOn i j := by
    refine ((hO i j).isGaugeTransformOn_iff (B := fun x => S.toMatrixCLM ∘L A j x) (by simp)).2 ?_
    refine ae_restrict_of_forall_mem (Opens.isOpen _).measurableSet fun x hx v => ?_
    simpa [gaugeAction_apply] using hgauge i j x hx.1 hx.2 v

end Smooth

/-! ### The curvature -/

variable (D : S.ConnectionOn P)

/-- **The local curvatures are related by the adjoint action**, `F i = Ad(O i j) (F j)` almost
everywhere on the overlaps, in dimension `d ≥ 3`. -/
theorem ae_curvature_eq (hd : 3 ≤ finrank ℝ E) {i j : P.ι}
    {F F' : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
    (hF : S.HasCurvatureOn (P.cover i) (D.potential i) F μ)
    (hF' : S.HasCurvatureOn (P.cover j) (D.potential j) F' μ) :
    ∀ᵐ x ∂μ.restrict (P.cover i ⊓ P.cover j : Opens E), ∀ v w, (F x v w : Matrix n n ℂ) =
      P.transition i j x * (F' x v w : Matrix n n ℂ) * (P.transition i j x)⁻¹ :=
  (D.isGaugeTransformOn i j).ae_curvature_eq (P.memWkpLoc_transition i j) hd
    ((D.isRoughPotential j).mono inf_le_right) (hF'.mono inf_le_right) (hF.mono inf_le_left)

/-- The sizes of the curvatures of the local potentials glue to one function. -/
private theorem exists_curvatureNorm (hd : 3 ≤ finrank ℝ E) : ∃ φ : E → ℝ, ∀ i F,
    S.HasCurvatureOn (P.cover i) (D.potential i) F μ →
      ∀ᵐ x ∂μ, x ∈ P.cover i → φ x = √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy) := by
  choose F hF using fun i => (D.isRoughPotential i).exists_hasCurvatureOn
  obtain ⟨φ, hφ⟩ := exists_forall_ae_mem_eq (μ := μ) P.cover
    (fun i x => √(2⁻¹ * (F i x).bilinearHilbertSchmidtEnergy)) fun i j => by
      have h := (D.isGaugeTransformOn i j).ae_bilinearHilbertSchmidtEnergy_curvature_eq
        (P.memWkpLoc_transition i j) hd ((D.isRoughPotential j).mono inf_le_right)
        ((hF j).mono inf_le_right) ((hF i).mono inf_le_left)
      filter_upwards [(ae_restrict_iff' (Opens.isOpen _).measurableSet).1 h] with x hx hi hj
      rw [hx ⟨hi, hj⟩]
  refine ⟨φ, fun i F' hF' => ?_⟩
  filter_upwards [hφ i, (ae_restrict_iff' (P.cover i).isOpen.measurableSet).1 ((hF i).ae_eq hF')]
    with x hx hFx hi
  rw [hx hi, hFx hi]

/-- The **curvature norm** `|F| = (∑_{j<k} |F_{jk}|²)^{1/2}` of a rough connection on `X`, in
dimension `d ≥ 3`. It is characterized almost everywhere on `X` by being the size of the curvature
of every local potential
(`TauCeti.CompactMatrixStructureGroup.ConnectionOn.ae_curvatureNorm_eq`). -/
def curvatureNorm (hd : 3 ≤ finrank ℝ E) : E → ℝ :=
  (D.exists_curvatureNorm hd).choose

/-- On each member of the cover, `|F|` is the size of the curvature of the local potential. -/
theorem ae_curvatureNorm_eq (hd : 3 ≤ finrank ℝ E) {i : P.ι}
    {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
    (hF : S.HasCurvatureOn (P.cover i) (D.potential i) F μ) :
    ∀ᵐ x ∂μ, x ∈ P.cover i →
      D.curvatureNorm hd x = √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy) :=
  (D.exists_curvatureNorm hd).choose_spec i F hF

/-- **The global curvature of an abelian rough connection.** If the structure group is commutative,
then the curvatures of the local potentials agree almost everywhere on the overlaps of the cover, in
dimension `d ≥ 3`, so a single two-form `F` is the curvature of every local potential. -/
theorem exists_forall_hasCurvatureOn [IsMulCommutative S.group] (hd : 3 ≤ finrank ℝ E) :
    ∃ F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra, ∀ i,
      S.HasCurvatureOn (P.cover i) (D.potential i) F μ := by
  choose F hF using fun i => (D.isRoughPotential i).exists_hasCurvatureOn
  obtain ⟨F', hF'⟩ := exists_forall_ae_mem_eq (μ := μ) P.cover F fun i j => by
    have h := (D.isGaugeTransformOn i j).curvature_ae_eq_of_isMulCommutative
      (P.memWkpLoc_transition i j) hd ((D.isRoughPotential j).mono inf_le_right)
      ((hF j).mono inf_le_right) ((hF i).mono inf_le_left)
    exact (ae_imp_of_ae_restrict h).mono fun x hx hi hj => hx ⟨hi, hj⟩
  exact ⟨F', fun i => (hF i).congr_ae_curvature
    (((ae_restrict_iff' (P.cover i).isOpen.measurableSet).2 (hF' i)).mono fun _ hx => hx.symm)⟩

/-- The curvature norm `|F|` is nonnegative almost everywhere on `X`. -/
theorem ae_curvatureNorm_nonneg (hd : 3 ≤ finrank ℝ E) :
    ∀ᵐ x ∂μ, x ∈ X → 0 ≤ D.curvatureNorm hd x := by
  suffices h : ∀ᵐ x ∂μ, x ∈ ⨆ i, P.cover i → 0 ≤ D.curvatureNorm hd x by
    rwa [P.iSup_cover] at h
  refine ae_mem_iSup_iff.2 fun i => ?_
  obtain ⟨F, hF⟩ := (D.isRoughPotential i).exists_hasCurvatureOn
  exact (D.ae_curvatureNorm_eq hd hF).mono fun x hx hi => hx hi ▸ Real.sqrt_nonneg _

/-- **Uniqueness of `|F|`.** Let `(W k)` be open sets with union `Y`, each contained in the member
`r k` of the cover of `P`. A function which on every `W k` is almost everywhere the size of a
curvature of the potential `A (r k)` is almost everywhere `|F|` on `Y`, in dimension `d ≥ 3`. -/
theorem ae_eq_curvatureNorm (hd : 3 ≤ finrank ℝ E) {κ : Type*} {r : κ → P.ι} {W : κ → Opens E}
    (hW : ∀ k, W k ≤ P.cover (r k)) (hY : ⨆ k, W k = Y) {φ : E → ℝ}
    {F : κ → E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
    (hF : ∀ k, S.HasCurvatureOn (W k) (D.potential (r k)) (F k) μ)
    (hφ : ∀ k, ∀ᵐ x ∂μ, x ∈ W k → φ x = √(2⁻¹ * (F k x).bilinearHilbertSchmidtEnergy)) :
    ∀ᵐ x ∂μ, x ∈ Y → φ x = D.curvatureNorm hd x := by
  rw [← hY, ae_mem_iSup_iff]
  intro k
  obtain ⟨F', hF'⟩ := (D.isRoughPotential (r k)).exists_hasCurvatureOn
  filter_upwards [hφ k, D.ae_curvatureNorm_eq hd hF',
    (ae_restrict_iff' (W k).isOpen.measurableSet).1 ((hF k).ae_eq (hF'.mono (hW k)))]
    with x hx hx' hFx hk
  rw [hx hk, hx' (hW k hk), hFx hk]

/-- The curvature norm of the connection on a refinement of the cover. -/
theorem ae_curvatureNorm_refine (hd : 3 ≤ finrank ℝ E) {κ : Type w'} (r : κ → P.ι)
    (W : κ → Opens E) (hW : ∀ k, W k ≤ P.cover (r k)) (hY : ⨆ k, W k = Y) :
    ∀ᵐ x ∂μ, x ∈ Y → (D.refine r W hW hY).curvatureNorm hd x = D.curvatureNorm hd x := by
  choose F hF using fun k => (D.isRoughPotential (r k)).exists_hasCurvatureOn
  exact D.ae_eq_curvatureNorm hd hW hY (fun k => (hF k).mono (hW k)) fun k =>
    (D.refine r W hW hY).ae_curvatureNorm_eq hd (i := k) ((hF k).mono (hW k))

/-- The curvature norm of the restriction of a connection. -/
theorem ae_curvatureNorm_restrict (hd : 3 ≤ finrank ℝ E) (hY : Y ≤ X) :
    ∀ᵐ x ∂μ, x ∈ Y → (D.restrict hY).curvatureNorm hd x = D.curvatureNorm hd x :=
  D.ae_curvatureNorm_refine hd _ _ (fun _ => inf_le_left) (P.restrict hY).iSup_cover

/-- **`|F| ∈ L^{d/2}_loc(X)`** for a rough connection on `X`, in dimension `d ≥ 3`. -/
theorem memLpLoc_curvatureNorm (hd : 3 ≤ finrank ℝ E) :
    MemLpLoc (finrank ℝ E / 2) X (D.curvatureNorm hd) μ := by
  suffices h : MemLpLoc (finrank ℝ E / 2) (⨆ i, P.cover i : Opens E) (D.curvatureNorm hd) μ by
    rwa [P.iSup_cover] at h
  refine (memLpLoc_iSup_iff _).2 fun i => ?_
  obtain ⟨F, hF⟩ := (D.isRoughPotential i).exists_hasCurvatureOn
  refine (hF.memLpLoc_sqrt_half_bilinearHilbertSchmidtEnergy (D.isRoughPotential i)).congr_ae ?_
  refine (ae_restrict_iff' (P.cover i).isOpen.measurableSet).2 ?_
  exact (D.ae_curvatureNorm_eq hd hF).mono fun x hx hi => (hx hi).symm

/-- For a structure group with trivial Lie algebra, for instance a finite one
(`TauCeti.CompactMatrixStructureGroup.subsingleton_normedLieAlgebra_of_countable`), every rough
connection is flat. -/
theorem ae_curvatureNorm_eq_zero_of_subsingleton [Subsingleton S.NormedLieAlgebra]
    (hd : 3 ≤ finrank ℝ E) : ∀ᵐ x ∂μ, x ∈ X → D.curvatureNorm hd x = 0 := by
  suffices h : ∀ᵐ x ∂μ, x ∈ ⨆ i, P.cover i → D.curvatureNorm hd x = 0 by
    rwa [P.iSup_cover] at h
  refine ae_mem_iSup_iff.2 fun i => ?_
  obtain ⟨F, hF⟩ := (D.isRoughPotential i).exists_hasCurvatureOn
  filter_upwards [D.ae_curvatureNorm_eq hd hF] with x hx hi
  rw [hx hi, Subsingleton.elim (F x) 0]
  simp

end ConnectionOn

end TauCeti.CompactMatrixStructureGroup
