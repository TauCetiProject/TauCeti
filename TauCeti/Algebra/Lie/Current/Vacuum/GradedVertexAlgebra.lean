/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.Grading
public import TauCeti.Algebra.Lie.Current.Vacuum.VertexAlgebra
public import TauCeti.Algebra.Vertex.WeightOne

/-!
# The affine vertex algebra is graded, with weight-one Lie algebra `L`

Let `V` be the vacuum module of the residue central extension of an invariant symmetric form `Φ`
on a Lie algebra `L` over a field `K` of characteristic zero, at the central value `a`, with its
affine vertex algebra structure `TauCeti.CurrentAlgebra.vacuumFormalVertexAxioms`. The creation
degree pieces `TauCeti.CurrentAlgebra.vacuumDegreePiece`, in which `x₋ₙ` raises the degree by `n`,
make `V` a graded formal vertex algebra (`TauCeti.CurrentAlgebra.vacuumGradedFormalVertexAxioms`):
the vacuum spans degree zero, and for `b` of degree `p` the mode `b₍ₙ₎` shifts the degree by
`p - n - 1`. This holds at every level and central value, including the critical level and `a = 0`.

The current fields `J^x(z)` have weight one for the eigenspace grading of the degree operator `L₀`,
which in characteristic zero is the creation-degree grading. Since the field of `xₙ b` is the `n`-th
product `J^x(z)₍ₙ₎ Y(b, z)`, and `n`-th products add weights and subtract `n + 1`, induction over
the generation of `V` by the modes shows that the field of every state of degree `p` has weight `p`.
The weight bookkeeping is `VertexOperator.HasWeight`, adapted from F. K. Popov's VOA project, as in
the Heisenberg case `TauCeti.HeisenbergFockSpace.gradedFormalVertexAxioms`. The graded structure and
the weight argument complete Popov's affine-vacuum argument in `VOA/Foundations/AffineLie.lean` of
Lean_VOA, revision faedf8eb9e3fe275d3ac09e645aac694e496e965. Fedor Popov supplied the formal source;
Leonardo Rastelli supplied informal mathematics.

The weight-one space consists of the generating states `x₋₁|0⟩`, and its Lie bracket
`x₍₀₎ y = [x, y]₋₁|0⟩` is the bracket of `L`. So `x ↦ x₋₁|0⟩` is a Lie algebra isomorphism from `L`
onto the weight-one Lie algebra of `V` (`TauCeti.CurrentAlgebra.vacuumWeightOneLieEquiv`). The first
product on weight one is the invariant form, `x₍₁₎ y = -a Φ(x, y) |0⟩`.

## Main definitions

* `TauCeti.CurrentAlgebra.vacuumGradedFormalVertexAxioms`: the affine vertex algebra, graded by
  creation degree.
* `TauCeti.CurrentAlgebra.vacuumWeightOneLieEquiv`: the Lie algebra isomorphism `x ↦ x₋₁|0⟩` from
  `L` onto the weight-one space.

## Main results

* `TauCeti.CurrentAlgebra.hasWeight_vacuumFormalVertexAxioms_field`: the field of a state of
  degree `p` has weight `p`.
* `TauCeti.CurrentAlgebra.ncoeff_one_field_vacuumWeightOneLieEquiv_apply`: the first product on
  weight one is `-a Φ`.

## References

* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §2.4, for the grading of
  the affine vertex algebra.
* V. Kac, *Vertex Algebras for Beginners*, 2nd ed., §4.7, for the affine vertex algebras.
* V. Kac, *Introduction to vertex algebras, Poisson vertex algebras, and integrable Hamiltonian
  PDE*, Proposition 4.5 and Theorem 4.1(a), for the Lie algebra on weight one.
* F. K. Popov and L. Rastelli, [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA),
  VOA/Foundations/AffineLie.lean, revision faedf8eb9e3fe275d3ac09e645aac694e496e965.
-/

public section

noncomputable section

open scoped VertexOperator
open LieAlgebra VertexOperator

namespace TauCeti.CurrentAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
variable (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

local notation "J" => currentField (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
  (Iff.mpr (isSmooth_envelopingAction_iff Φ hΦ hΦs a)
    (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))

/-- The eigenspaces of the degree operator `L₀`, indexed by integers. -/
local notation "G" => fun q : ℤ ↦ Module.End.eigenspace (vacuumDegreeOperator Φ hΦ hΦs a) (q : K)

/-- The integer eigenspaces of the degree operator form the complete grading underlying the
canonical natural PBW grading. -/
theorem isInternal_integer_eigenspaces_vacuumDegreeOperator : DirectSum.IsInternal G := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact (Module.End.eigenspaces_iSupIndep (vacuumDegreeOperator Φ hΦ hΦs a)).comp
      (Int.cast_injective (α := K))
  · have hle : (⨆ n : ℕ, vacuumDegreePiece Φ hΦ hΦs a n) ≤ ⨆ q : ℤ, G q := by
      refine iSup_le fun n ↦ (vacuumDegreePiece_le_eigenspace Φ hΦ hΦs a n).trans ?_
      simpa only [Int.cast_natCast] using (le_iSup G (n : ℤ))
    rw [(isInternal_vacuumDegreePiece Φ hΦ hΦs a).submodule_iSup_eq_top] at hle
    exact top_unique hle

/-- The states whose field has weight `p` for the eigenspace grading of `L₀`. -/
private def weightSubmodule (p : ℤ) : Submodule K (VacuumModule Φ hΦ hΦs a) where
  carrier := {v | HasWeight G p ((vacuumFormalVertexAxioms Φ hΦ hΦs a).field v)}
  add_mem' {v w} hv hw := by
    rw [Set.mem_ofPred_eq, map_add]
    exact HasWeight.add hv hw
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero]
    exact hasWeight_zero _ _
  smul_mem' r v hv := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact HasWeight.smul hv r

private theorem mem_weightSubmodule_iff (p : ℤ) (v : VacuumModule Φ hΦ hΦs a) :
    v ∈ weightSubmodule Φ hΦ hΦs a p ↔
      HasWeight G p ((vacuumFormalVertexAxioms Φ hΦ hΦs a).field v) :=
  Iff.rfl

/-- A mode applied to a vector of degree `p` whose field has weight `p` stays among such vectors,
in the appropriate degree. -/
private theorem ncoeff_currentField_apply_mem_iSup (x : L) (n : ℤ) {p : ℕ}
    {v : VacuumModule Φ hΦ hΦs a} (hv : v ∈ vacuumDegreePiece Φ hΦ hΦs a p)
    (hw : v ∈ weightSubmodule Φ hΦ hΦs a p) :
    ((J x)[[n]]) v ∈
      ⨆ q : ℕ, vacuumDegreePiece Φ hΦ hΦs a q ⊓ weightSubmodule Φ hΦ hΦs a q := by
  rw [vacuumDegreePiece_eq_eigenspace] at hv
  have hmem := ncoeff_currentField_apply_mem_eigenspace_vacuumDegreeOperator x n hv
  -- The field of `xₙ v` is the `n`-th product of `J^x` with the field of `v`.
  have hweight : ((J x)[[n]]) v ∈ weightSubmodule Φ hΦ hΦs a (p - n) := by
    rw [mem_weightSubmodule_iff, vacuumFormalVertexAxioms_field_ncoeff_currentField_apply]
    have hJ : HasWeight G 1 (J x) := by
      simpa only [zero_add] using hasWeight_currentField (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs)
        (a := a) 0 x
    convert hJ.nthProduct hw n using 1
    ring
  rw [show (p : K) - n = ((p - n : ℤ) : K) by norm_cast] at hmem
  rcases le_or_gt 0 ((p : ℤ) - n) with hpn | hpn
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpn
    refine Submodule.mem_iSup_of_mem m (Submodule.mem_inf.mpr ⟨?_, hm ▸ hweight⟩)
    rwa [vacuumDegreePiece_eq_eigenspace_intCast, ← hm]
  · rw [eigenspace_vacuumDegreeOperator_intCast_eq_bot Φ hΦ hΦs a hpn] at hmem
    rw [(Submodule.mem_bot K).mp hmem]
    exact Submodule.zero_mem _

/-- **Field weights in the affine vertex algebra.** The field of a state of creation degree `p` has
weight `p` for the eigenspace grading of the degree operator `L₀`: its mode `n` maps the
`q`-eigenspace to the `(q + p - n - 1)`-eigenspace. -/
theorem hasWeight_vacuumFormalVertexAxioms_field {p : ℕ} {v : VacuumModule Φ hΦ hΦs a}
    (hv : v ∈ vacuumDegreePiece Φ hΦ hΦs a p) :
    HasWeight (fun q : ℤ ↦ (vacuumDegreeOperator Φ hΦ hΦs a).eigenspace (q : K)) p
      ((vacuumFormalVertexAxioms Φ hΦ hΦs a).field v) := by
  -- The states of degree `q` whose field has weight `q` contain the vacuum and are stable under
  -- the modes, so they span the vacuum module; by independence they fill each degree piece.
  have htop : ⨆ q : ℕ, vacuumDegreePiece Φ hΦ hΦs a q ⊓ weightSubmodule Φ hΦ hΦs a q = ⊤ := by
    refine eq_top_of_vacuum_mem_of_forall_ncoeff_currentField_apply_mem ?_ fun x n v hv ↦ ?_
    · refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
      · rw [vacuumDegreePiece_zero_eq_span]
        exact Submodule.mem_span_singleton_self _
      · rw [mem_weightSubmodule_iff, ← vacuumFormalVertexAxioms_vacuum Φ hΦ hΦs a,
          FormalVertexAxioms.field_vacuum]
        exact hasWeight_idField _
    · induction hv using Submodule.iSup_induction' with
      | mem q w hw =>
        obtain ⟨hw₁, hw₂⟩ := Submodule.mem_inf.mp hw
        exact ncoeff_currentField_apply_mem_iSup Φ hΦ hΦs a x n hw₁ hw₂
      | zero => simp
      | add w₁ w₂ _ _ h₁ h₂ => simpa only [map_add] using Submodule.add_mem _ h₁ h₂
  have heq := congrFun (((isInternal_vacuumDegreePiece Φ hΦ hΦs a).submodule_iSupIndep
    |>.le_iff_eq_of_iSup_eq_top htop).mp fun q ↦ inf_le_left) p
  rw [← heq] at hv
  exact (Submodule.mem_inf.mp hv).2

/-- Extend the natural-piece field-weight theorem to every integer degree eigenspace. -/
theorem hasWeight_field_of_mem_integer_eigenspace {d : ℤ}
    {v : VacuumModule Φ hΦ hΦs a} (hv : v ∈ G d) :
    HasWeight G d ((vacuumFormalVertexAxioms Φ hΦ hΦs a).field v) := by
  by_cases hd : 0 ≤ d
  · have heq : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
    rw [← heq] at hv ⊢
    have hnat : v ∈ vacuumDegreePiece Φ hΦ hΦs a d.toNat := by
      simpa only [vacuumDegreePiece_eq_eigenspace_intCast] using hv
    exact hasWeight_vacuumFormalVertexAxioms_field Φ hΦ hΦs a hnat
  · have hbot : G d = ⊥ :=
      eigenspace_vacuumDegreeOperator_intCast_eq_bot Φ hΦ hΦs a (lt_of_not_ge hd)
    rw [hbot, Submodule.mem_bot] at hv
    subst v
    simpa only [map_zero] using hasWeight_zero G d

/-- **The graded affine vertex algebra.** Over a field of characteristic zero, the affine vertex
algebra on the vacuum module is graded by creation degree, in which `x₋ₙ` raises the degree by `n`:
degree zero is the vacuum line, and for `b` of degree `p` the mode `b₍ₙ₎` shifts the degree by
`p - n - 1`. This holds at every level and central value. -/
def vacuumGradedFormalVertexAxioms : GradedFormalVertexAxioms K (VacuumModule Φ hΦ hΦs a) :=
  GradedFormalVertexAxioms.ofIntGradingWithNaturalPieces
    (vacuumFormalVertexAxioms Φ hΦ hΦs a) G (vacuumDegreePiece Φ hΦ hΦs a)
    (vacuumDegreePiece_eq_eigenspace_intCast Φ hΦ hΦs a)
    (isInternal_integer_eigenspaces_vacuumDegreeOperator Φ hΦ hΦs a)
    (by
      rw [vacuumFormalVertexAxioms_vacuum]
      exact (vacuumDegreePiece_eq_eigenspace_intCast Φ hΦ hΦs a 0).symm.trans
        (vacuumDegreePiece_zero_eq_span Φ hΦ hΦs a))
    (fun _ hd ↦ eigenspace_vacuumDegreeOperator_intCast_eq_bot Φ hΦ hΦs a hd)
    (hasWeight_field_of_mem_integer_eigenspace Φ hΦ hΦs a)

/-- The underlying formal vertex algebra is the affine vertex algebra. -/
@[simp]
theorem vacuumGradedFormalVertexAxioms_toFormalVertexAxioms :
    (vacuumGradedFormalVertexAxioms Φ hΦ hΦs a).toFormalVertexAxioms =
      vacuumFormalVertexAxioms Φ hΦ hΦs a :=
  by
    simp only [vacuumGradedFormalVertexAxioms,
      GradedFormalVertexAxioms.ofIntGradingWithNaturalPieces_toFormalVertexAxioms]

/-- The graded affine structure retains the canonical reconstructed field. -/
theorem vacuumGradedFormalVertexAxioms_field :
    (vacuumGradedFormalVertexAxioms Φ hΦ hΦs a).field =
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).field := by
  simp only [vacuumGradedFormalVertexAxioms_toFormalVertexAxioms]

/-- The weight spaces are the creation-degree pieces. -/
@[simp]
theorem vacuumGradedFormalVertexAxioms_grading :
    (vacuumGradedFormalVertexAxioms Φ hΦ hΦs a).grading = vacuumDegreePiece Φ hΦ hΦs a :=
  by
    funext n
    simp only [vacuumGradedFormalVertexAxioms,
      GradedFormalVertexAxioms.ofIntGradingWithNaturalPieces_grading]

/-! ### The weight-one Lie algebra -/

/-- The generating state `x₋₁|0⟩` has weight one. -/
private theorem ncoeff_currentField_vacuum_mem_grading_one (x : L) :
    ((J x)[[-1]]) (vacuum Φ hΦ hΦs a) ∈ (vacuumGradedFormalVertexAxioms Φ hΦ hΦs a).grading 1 := by
  rw [vacuumGradedFormalVertexAxioms_grading, mem_vacuumDegreePiece_one_iff]
  exact ⟨x, by rw [ncoeff_currentField, envelopingAction_apply]⟩

/-- The Lie algebra morphism `x ↦ x₋₁|0⟩` from `L` to the weight-one Lie algebra. -/
private def vacuumWeightOneLieHom :
    L →ₗ⁅K⁆ (vacuumGradedFormalVertexAxioms Φ hΦ hΦs a).grading 1 where
  toFun x := ⟨((J x)[[-1]]) (vacuum Φ hΦ hΦs a),
    ncoeff_currentField_vacuum_mem_grading_one Φ hΦ hΦs a x⟩
  map_add' x y := Subtype.ext <| by simp
  map_smul' r x := Subtype.ext <| by simp
  map_lie' {x y} := Subtype.ext <| by
    rw [GradedFormalVertexAxioms.coe_lie, vacuumGradedFormalVertexAxioms_toFormalVertexAxioms,
      vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum,
      ncoeff_zero_currentField_ncoeff_currentField_vacuum]

/-- The morphism `x ↦ x₋₁|0⟩`, written as the action of `x ⊗ t⁻¹` on the vacuum. -/
private theorem coe_vacuumWeightOneLieHom_apply (x : L) :
    (vacuumWeightOneLieHom Φ hΦ hΦs a x : VacuumModule Φ hΦ hΦs a) =
      ofTwoCocycle.envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
        (HahnSeries.single (-1) (1 : K) ⊗ₜ[K] x) • vacuum Φ hΦ hΦs a := by
  simp only [vacuumWeightOneLieHom, LieHom.coe_mk, ncoeff_currentField, envelopingAction_apply]

/-- **The weight-one Lie algebra of the affine vertex algebra is `L`.** The map `x ↦ x₋₁|0⟩` is a
Lie algebra isomorphism from `L` onto the weight-one space of the graded affine vertex algebra, with
its bracket `x₍₀₎ y`. This holds at every level and central value, including the critical level and
`a = 0`. -/
def vacuumWeightOneLieEquiv : L ≃ₗ⁅K⁆ (vacuumGradedFormalVertexAxioms Φ hΦ hΦs a).grading 1 :=
  LieEquiv.ofBijective (vacuumWeightOneLieHom Φ hΦ hΦs a)
    ⟨fun x y hxy ↦ envelopingι_single_smul_vacuum_injective (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs)
      (a := a) (m := -1) (by norm_num) (by
        simpa only [coe_vacuumWeightOneLieHom_apply] using congrArg Subtype.val hxy),
    fun v ↦ by
      have hv : (v : VacuumModule Φ hΦ hΦs a) ∈ vacuumDegreePiece Φ hΦ hΦs a 1 := by
        simpa only [vacuumGradedFormalVertexAxioms_grading] using v.property
      obtain ⟨x, hx⟩ := (mem_vacuumDegreePiece_one_iff Φ hΦ hΦs a v).mp hv
      exact ⟨x, Subtype.ext <| (coe_vacuumWeightOneLieHom_apply Φ hΦ hΦs a x).trans hx⟩⟩

/-- The isomorphism sends `x` to the generating state `x₋₁|0⟩`. -/
@[simp]
theorem coe_vacuumWeightOneLieEquiv_apply (x : L) :
    (vacuumWeightOneLieEquiv Φ hΦ hΦs a x : VacuumModule Φ hΦ hΦs a) =
      ((J x)[[-1]]) (vacuum Φ hΦ hΦs a) :=
  (rfl)

/-- **The first product on weight one is the invariant form:** `x₍₁₎ y = -a Φ(x, y) |0⟩` for the
weight-one states `x₋₁|0⟩` and `y₋₁|0⟩`. -/
theorem ncoeff_one_field_vacuumWeightOneLieEquiv_apply (x y : L) :
    (((vacuumGradedFormalVertexAxioms Φ hΦ hΦs a).field
        (vacuumWeightOneLieEquiv Φ hΦ hΦs a x))[[1]]) (vacuumWeightOneLieEquiv Φ hΦ hΦs a y) =
      -(a * Φ x y) • vacuum Φ hΦ hΦs a := by
  rw [coe_vacuumWeightOneLieEquiv_apply, coe_vacuumWeightOneLieEquiv_apply,
    vacuumGradedFormalVertexAxioms_toFormalVertexAxioms,
    vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum,
    ncoeff_one_currentField_ncoeff_currentField_vacuum]

end TauCeti.CurrentAlgebra
