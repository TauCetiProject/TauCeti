/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Ray.Abelian
public import TauCeti.Geometry.ScatteringDiagram.KS.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.PositiveDegrees.Ray.Commensurable
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Label groups of KS walls are supported-ray groups

Let `σ` be a subset of a Kontsevich–Soibelman space whose vector span is the kernel of the normal
of a nonzero allowed degree `n`, for instance a wall of a finite KS complex cooriented by `n`.
In a torsion-free degree group every nonzero allowed degree vanishing on `σ` lies on the supported
ray of `n`: nested normal kernels force equal positive natural multiples, read off at the degree
point. Hence the Lie algebra `g(σ) = ⨁_{σ ⊆ m⊥} g_m` orthogonal to `σ` is the ray Lie algebra of
that supported ray, for every positive grading.

For a wall `P` of a `KSComplex`, its label group at order `k` is therefore the finite
supported-ray BCH subgroup of its coorienting degree, and every wall label has its logarithm in
that ray Lie algebra. When rays are abelian (`TauCeti.IsAbelianRays`), any two elements of the
label group of one wall commute, and coincident walls can be merged without choosing an order.

## References

* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*, §1.1,
  [arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2).
* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §§2–3,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/Ray.lean` and
  `Mei/Geometry/ScatteringDiagram/KS/Space.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original authors: Claude, Codex.
-/

public section

noncomputable section

namespace TauCeti

namespace KSSpace

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i} (s : KSSpace h)

/-- The zero degree has the zero normal. -/
@[simp]
theorem normal_zero : s.normal 0 = 0 := LinearMap.ext fun _ => by simp

/-- A degree whose real normal vanishes is torsion in the degree group. -/
theorem exists_pos_nsmul_eq_zero_of_normal_eq_zero {n : N} (hn : s.normal n = 0) :
    ∃ k : ℕ, 0 < k ∧ k • n = 0 := by
  have htmul : (1 : ℚ) ⊗ₜ[ℤ] n = 0 := by
    by_contra hne
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hne
    let φ : N →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp
      (f.toAddMonoidHom.comp (TensorProduct.mk ℤ ℚ N 1).toAddMonoidHom)
    have he := LinearMap.congr_fun hn (s.evaluation.symm φ)
    simp only [normal_apply, LinearEquiv.apply_symm_apply, LinearMap.zero_apply, φ,
      AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, Rat.coe_castHom, Rat.cast_eq_zero,
      LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply] at he
    exact hf he
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ N 1)).mp htmul
  have hc0 : (c : ℤ) ≠ 0 := nonZeroDivisors.ne_zero c.property
  refine ⟨(c : ℤ).natAbs, Int.natAbs_pos.mpr hc0, ?_⟩
  have hnat : ((c : ℤ).natAbs : ℤ) • n = 0 := by
    rcases Int.natAbs_eq (c : ℤ) with hpos | hneg
    · exact hpos ▸ hc
    · exact neg_eq_zero.mp (by rw [← neg_smul, ← hneg]; exact hc)
  simpa only [natCast_zsmul] using hnat

/-- In a degree group with unique division, a degree with zero normal is zero. -/
@[simp]
theorem normal_eq_zero_iff [HasUniqueDiv N] {n : N} : s.normal n = 0 ↔ n = 0 := by
  refine ⟨fun hn => ?_, fun hn => hn ▸ s.normal_zero⟩
  obtain ⟨k, hk, hkn⟩ := s.exists_pos_nsmul_eq_zero_of_normal_eq_zero hn
  exact HasUniqueDiv.nsmul_right_injective hk.ne' (hkn.trans (smul_zero k).symm)

/-- A torsion-free degree group carrying a KS space is finitely generated over `ℤ`. -/
theorem finite (s : KSSpace h) [HasUniqueDiv N] : Module.Finite ℤ N := by
  let _ := h.free
  let _ := h.finite
  let ev : N →ₗ[ℤ] Module.Dual ℤ (N →+ ℤ) :=
    { toFun := fun n => (AddMonoidHom.eval n).toIntLinearMap
      map_add' := fun a b => LinearMap.ext fun m => by simp
      map_smul' := fun r a => LinearMap.ext fun m => by simp }
  have hinj : Function.Injective ev := (injective_iff_map_eq_zero ev).mpr fun n hn => by
    apply s.normal_eq_zero_iff.mp
    rw [s.normal_eq_realCharacter]
    have hev : AddMonoidHom.eval n = 0 := AddMonoidHom.ext fun m => LinearMap.congr_fun hn m
    rw [hev, map_zero]
  exact Module.Finite.equiv (LinearEquiv.ofInjective ev hinj).symm

/-- A torsion-free degree group carrying a KS space is free over `ℤ`. -/
theorem free (s : KSSpace h) [HasUniqueDiv N] : Module.Free ℤ N := by
  have := s.finite
  exact Module.free_of_finite_type_torsion_free'

variable {d : PositiveDegrees N}

/-- Two allowed degrees whose normals have nested kernels, with the second nonzero, have equal
positive natural multiples. -/
theorem exists_nsmul_eq_nsmul_of_ker_normal_le (d : PositiveDegrees N)
    {n m : N} (hn : n ∈ d.monoid) (hm : m ∈ d.monoid) (hm0 : m ≠ 0)
    (hker : LinearMap.ker (s.normal n) ≤ LinearMap.ker (s.normal m)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a • m = b • n := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact (s.normal_degreePoint_pos d hm hm0).ne' (hker (by simp [s.normal_zero]))
  have hdn := d.degree_pos hn hn0
  have hdm := d.degree_pos hm hm0
  have hzero : s.normal ((d.degree n).toNat • m - (d.degree m).toNat • n) = 0 := by
    ext θ
    have hmul := Module.Dual.mul_apply_eq_mul_apply_of_ker_le_ker hker (s.degreePoint d) θ
    have hn' : ((d.degree n).toNat : ℝ) = d.degree n := by exact_mod_cast Int.toNat_of_nonneg hdn.le
    have hm' : ((d.degree m).toNat : ℝ) = d.degree m := by exact_mod_cast Int.toNat_of_nonneg hdm.le
    simp only [normal_apply, map_sub, map_nsmul, nsmul_eq_mul, hn', hm', LinearMap.zero_apply]
    simp only [normal_apply, evaluation_degreePoint] at hmul
    exact sub_eq_zero.mpr hmul
  obtain ⟨t, ht, htx⟩ := s.exists_pos_nsmul_eq_zero_of_normal_eq_zero hzero
  refine ⟨t * (d.degree n).toNat, t * (d.degree m).toNat,
    Nat.mul_pos ht (by omega), Nat.mul_pos ht (by omega), ?_⟩
  rw [mul_smul, mul_smul, ← sub_eq_zero, ← smul_sub]
  exact htx

/-- Degrees on two supported rays whose normals have nested kernels lie on the same ray. -/
theorem eq_of_mem_rayDegrees_of_ker_normal_le [HasUniqueDiv N] {v w : SupportedRay d}
    {n m : N} (hn : n ∈ v.rayDegrees) (hm : m ∈ w.rayDegrees)
    (hker : LinearMap.ker (s.normal n) ≤ LinearMap.ker (s.normal m)) : v = w := by
  obtain ⟨a, b, ha, hb, hab⟩ := s.exists_nsmul_eq_nsmul_of_ker_normal_le d
    (SupportedRay.mem_rayDegrees.mp hn).1 (SupportedRay.mem_rayDegrees.mp hm).1
    (SupportedRay.ne_zero_of_mem_rayDegrees hm) hker
  exact SupportedRay.eq_of_mem_rayDegrees (SupportedRay.nsmul_mem_rayDegrees hn hb)
    (hab ▸ SupportedRay.nsmul_mem_rayDegrees hm ha)

/-- Every degree on a supported ray vanishes at a point where one degree of the ray vanishes. -/
theorem evaluation_eq_zero_of_mem_rayDegrees {w : SupportedRay d} {n m : N}
    (hn : n ∈ w.rayDegrees) (hm : m ∈ w.rayDegrees) {θ : V}
    (hθ : s.evaluation θ n = 0) : s.evaluation θ m = 0 := by
  obtain ⟨-, a, ha, rfl⟩ := SupportedRay.mem_rayDegrees.mp hn
  obtain ⟨-, b, -, rfl⟩ := SupportedRay.mem_rayDegrees.mp hm
  rw [map_zsmul, zsmul_eq_mul, mul_eq_zero, Int.cast_eq_zero] at hθ
  rw [map_zsmul, hθ.resolve_left ha.ne', smul_zero]

/-- The normal of a degree on a supported ray is a positive multiple of the normal of the
primitive generator. -/
theorem exists_normal_eq_smul_of_mem_rayDegrees {w : SupportedRay d} {n : N}
    (hn : n ∈ w.rayDegrees) : ∃ a : ℝ, 0 < a ∧ s.normal n = a • s.normal w.generator := by
  obtain ⟨-, a, ha, rfl⟩ := SupportedRay.mem_rayDegrees.mp hn
  refine ⟨a, Int.cast_pos.mpr ha, LinearMap.ext fun θ => ?_⟩
  simp [zsmul_eq_mul]

/-- The vector span of a set annihilated by a degree lies in the kernel of its normal. -/
private theorem vectorSpan_le_ker_normal {σ : Set V} {m : N}
    (hσ : ∀ θ ∈ σ, s.evaluation θ m = 0) : vectorSpan ℝ σ ≤ LinearMap.ker (s.normal m) := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨θ, hθ, θ', hθ', rfl⟩
  simp [hσ θ hθ, hσ θ' hθ']

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (ℒ : N → Submodule R L) [SetLike.GradedBracket ℒ ℒ]

/-- The Lie algebra of a supported ray is orthogonal to every set on which one of its degrees
vanishes. -/
theorem rayLieSubalgebra_le_orthogonalLieSubalgebra
    {σ : Set V} {w : SupportedRay d} {n : N}
    (hn : n ∈ w.rayDegrees) (hσ : ∀ θ ∈ σ, s.evaluation θ n = 0) :
    rayLieSubalgebra ℒ w ≤ orthogonalLieSubalgebra ℒ (s.evaluation '' σ) := by
  refine (rayLieSubalgebra_le_iff ℒ w _).mpr fun m hm => le_orthogonalLieSubalgebra ℒ ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact s.evaluation_eq_zero_of_mem_rayDegrees hn hm (hσ θ hθ)

/-- If the vector span of `σ` contains the kernel of the normal of a degree on a supported ray,
the Lie algebra orthogonal to `σ` is the Lie algebra of that ray. -/
theorem orthogonalLieSubalgebra_eq_rayLieSubalgebra
    [HasUniqueDiv N] [IsPositiveGrading d ℒ]
    {σ : Set V} {w : SupportedRay d} {n : N} (hn : n ∈ w.rayDegrees)
    (hσ : ∀ θ ∈ σ, s.evaluation θ n = 0)
    (hker : LinearMap.ker (s.normal n) ≤ vectorSpan ℝ σ) :
    orthogonalLieSubalgebra ℒ (s.evaluation '' σ) = rayLieSubalgebra ℒ w := by
  refine le_antisymm ?_ (s.rayLieSubalgebra_le_orthogonalLieSubalgebra ℒ hn hσ)
  rw [orthogonalLieSubalgebra_def, supportedLieSubalgebra_le_iff]
  intro m hm
  simp only [AddSubsemigroup.mem_iInf, AddSubmonoid.mem_toSubsemigroup, AddMonoidHom.mem_mker,
    Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hm
  by_cases hm0 : m ∉ d.monoid ∨ m = 0
  · rw [IsPositiveGrading.eq_bot (d := d) (ℒ := ℒ) m hm0]; exact bot_le
  simp only [not_or, not_not] at hm0
  obtain ⟨_, b, -, hb, hab⟩ := s.exists_nsmul_eq_nsmul_of_ker_normal_le d
    (SupportedRay.mem_rayDegrees.mp hn).1 hm0.1 hm0.2 (hker.trans (s.vectorSpan_le_ker_normal hm))
  exact le_rayLieSubalgebra ℒ (SupportedRay.mem_rayDegrees_of_nsmul_eq_nsmul hn hm0.1 hb hab)

/-- With abelian rays, elements of a nilpotent BCH group whose logarithms lie in the Lie algebra
orthogonal to `σ` commute whenever `vectorSpan ℝ σ` contains the kernel of some degree normal. -/
theorem commute_of_log_mem_orthogonalLieSubalgebra
    (d : PositiveDegrees N) [HasUniqueDiv N] [IsPositiveGrading d ℒ] [IsAbelianRays d ℒ]
    [LieAlgebra ℚ L] [LieRing.IsNilpotent L]
    {σ : Set V} {n : N} (hker : LinearMap.ker (s.normal n) ≤ vectorSpan ℝ σ)
    {g g' : BCHGroup L}
    (hg : BCHGroup.log g ∈ orthogonalLieSubalgebra ℒ (s.evaluation '' σ))
    (hg' : BCHGroup.log g' ∈ orthogonalLieSubalgebra ℒ (s.evaluation '' σ)) :
    Commute g g' := by
  by_cases hex : ∃ m ∈ d.monoid, m ≠ 0 ∧ ∀ θ ∈ σ, s.evaluation θ m = 0
  · obtain ⟨m, hm, hm0, hσm⟩ := hex
    let := h.finiteDimensional
    have hle := hker.trans (s.vectorSpan_le_ker_normal hσm)
    have hn0 : s.normal n ≠ 0 := fun hz => s.normal_ne_zero d hm hm0 <|
      LinearMap.ker_eq_top.mp (top_unique ((by rw [hz, LinearMap.ker_zero] : ⊤ ≤ _).trans hle))
    have hkeq : LinearMap.ker (s.normal n) = LinearMap.ker (s.normal m) :=
      Submodule.eq_of_le_of_finrank_le hle (by
        have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hn0
        have h2 := Module.Dual.finrank_ker_add_one_of_ne_zero (s.normal_ne_zero d hm hm0)
        omega)
    have := s.free
    obtain ⟨w, hw⟩ := d.exists_supportedRay hm hm0
    rw [s.orthogonalLieSubalgebra_eq_rayLieSubalgebra ℒ hw hσm (hkeq ▸ hker)] at hg hg'
    exact BCHGroup.commute_of_lie_log_eq_zero (LieSubalgebra.lie_eq_zero_of_mem hg hg')
  · have hbot : orthogonalLieSubalgebra ℒ (s.evaluation '' σ) = ⊥ := by
      rw [eq_bot_iff, orthogonalLieSubalgebra_def, supportedLieSubalgebra_le_iff]
      intro m hm
      simp only [AddSubsemigroup.mem_iInf, AddSubmonoid.mem_toSubsemigroup, AddMonoidHom.mem_mker,
        Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hm
      by_cases hm0 : m ∉ d.monoid ∨ m = 0
      · rw [IsPositiveGrading.eq_bot (d := d) (ℒ := ℒ) m hm0]; exact bot_le
      · simp only [not_or, not_not] at hm0
        exact (hex ⟨m, hm0.1, hm0.2, hm⟩).elim
    rw [hbot, LieSubalgebra.mem_bot] at hg hg'
    exact BCHGroup.commute_of_lie_log_eq_zero (by rw [hg, hg', lie_zero])

end KSSpace

namespace KSComplex

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {C : FinitePolyhedralComplex h} {k : ℕ} (D : KSComplex s d ℒ C k)

/-- The supported primitive ray of the coorienting degree of a KS wall. -/
def wallRay [HasUniqueDiv N] (P : C.walls) : SupportedRay d := by
  have := s.free
  exact (d.exists_supportedRay (D.degree P).property.1 (D.degree P).property.2).choose

/-- The coorienting degree of a KS wall belongs to its supported ray. -/
theorem degree_mem_wallRay [HasUniqueDiv N] (P : C.walls) :
    (D.degree P : N) ∈ (D.wallRay P).rayDegrees := by
  have := s.free
  exact (d.exists_supportedRay (D.degree P).property.1 (D.degree P).property.2).choose_spec

/-- The Lie algebra orthogonal to a wall of a KS complex is the Lie algebra of the supported ray
of its coorienting degree, for every positive grading. -/
theorem orthogonalLieSubalgebra_eq_rayLieSubalgebra [HasUniqueDiv N]
    {R' L' : Type*} [CommRing R'] [LieRing L'] [LieAlgebra R' L']
    (ℳ : N → Submodule R' L') [SetLike.GradedBracket ℳ ℳ] [IsPositiveGrading d ℳ]
    (P : C.walls) {w : SupportedRay d} (hw : (D.degree P : N) ∈ w.rayDegrees) :
    orthogonalLieSubalgebra ℳ (s.evaluation '' (P : Set V)) = rayLieSubalgebra ℳ w :=
  s.orthogonalLieSubalgebra_eq_rayLieSubalgebra ℳ hw
    (fun x hx => by simpa only [← KSSpace.normal_apply] using D.normal_eq_zero P x hx)
    (by rw [D.ker_normal P, direction_affineSpan])

/-- The label subgroup of a wall is the finite supported-ray BCH subgroup of its coorienting
degree. -/
theorem labelSubgroup_eq_rayLieSubalgebra [HasUniqueDiv N] (P : C.walls)
    {w : SupportedRay d} (hw : (D.degree P : N) ∈ w.rayDegrees) :
    s.labelSubgroup d ℒ (P : Set V) k =
      ((rayLieSubalgebra (d.truncatedGrading ℒ k) w).incl.restrictScalars ℚ).range.bchSubgroup := by
  ext a
  rw [s.mem_labelSubgroup_iff_log_mem d ℒ, D.orthogonalLieSubalgebra_eq_rayLieSubalgebra _ P hw]
  simp

/-- The logarithm of every wall label lies in the truncated ray Lie algebra of its coorienting
degree. -/
theorem log_label_mem_rayLieSubalgebra [HasUniqueDiv N] (P : C.walls)
    {w : SupportedRay d} (hw : (D.degree P : N) ∈ w.rayDegrees) :
    BCHGroup.log (D.label P) ∈ rayLieSubalgebra (d.truncatedGrading ℒ k) w := by
  rw [← D.orthogonalLieSubalgebra_eq_rayLieSubalgebra _ P hw]
  exact (s.mem_labelSubgroup_iff_log_mem d ℒ).mp (D.label_mem P)

/-- Equal nonidentity wall labels have coorientations with the same sign on every vector, even
when the walls belong to different complexes. -/
theorem normal_pos_iff_of_label_eq {C' : FinitePolyhedralComplex h} (E : KSComplex s d ℒ C' k)
    (P : C.walls) (Q : C'.walls) (hne : D.label P ≠ 1)
    (heq : D.label P = E.label Q) (v : V) :
    0 < s.normal (D.degree P) v ↔ 0 < s.normal (E.degree Q) v := by
  have hlog : BCHGroup.log (D.label P) ≠ 0 := fun hz =>
    hne (BCHGroup.log.injective (hz.trans BCHGroup.log_one.symm))
  have hex : ∃ m : N,
      (DirectSum.decompose (d.truncatedGrading ℒ k) (BCHGroup.log (D.label P)) m :
        d.truncatedLie ℒ k) ≠ 0 := by
    by_contra! hzero
    exact hlog ((DirectSum.decompose (d.truncatedGrading ℒ k)).injective
      (DFinsupp.ext fun m => Subtype.ext (by simpa using hzero m)))
  obtain ⟨m, hm⟩ := hex
  have hm_pos : m ∈ d.monoid ∧ m ≠ 0 := by
    by_contra hnot
    have hbot := IsPositiveGrading.eq_bot (d := d) (ℒ := d.truncatedGrading ℒ k) m
      ((not_and_or.mp hnot).imp_right not_not.mp)
    exact hm (by simpa [hbot] using
      (DirectSum.decompose (d.truncatedGrading ℒ k) (BCHGroup.log (D.label P)) m).property)
  have hker {C'' : FinitePolyhedralComplex h} (F : KSComplex s d ℒ C'' k) (R' : C''.walls)
      (hR : D.label P = F.label R') :
      LinearMap.ker (s.normal (F.degree R')) ≤ LinearMap.ker (s.normal m) := by
    rw [F.ker_normal R', direction_affineSpan]
    exact s.vectorSpan_le_ker_normal fun x hx => by
      by_contra hne0
      exact hm ((s.mem_labelSubgroup_iff d ℒ).mp (hR ▸ F.label_mem R') x hx m hne0)
  have hmulP := Module.Dual.mul_apply_eq_mul_apply_of_ker_le_ker (hker D P rfl) (s.degreePoint d) v
  have hmulQ := Module.Dual.mul_apply_eq_mul_apply_of_ker_le_ker (hker E Q heq) (s.degreePoint d) v
  have hdm := s.normal_degreePoint_pos d hm_pos.1 hm_pos.2
  rw [← mul_pos_iff_of_pos_left hdm, ← hmulP, mul_pos_iff_of_pos_left (D.normal_degreePoint_pos P),
    ← mul_pos_iff_of_pos_left (E.normal_degreePoint_pos Q), hmulQ, mul_pos_iff_of_pos_left hdm]

/-- With abelian rays, any two elements of the label subgroup of a wall commute. -/
theorem commute_of_mem_labelSubgroup [HasUniqueDiv N] [IsAbelianRays d ℒ]
    (D : KSComplex s d ℒ C k) (P : C.walls) {g g' : BCHGroup (d.truncatedLie ℒ k)}
    (hg : g ∈ s.labelSubgroup d ℒ (P : Set V) k)
    (hg' : g' ∈ s.labelSubgroup d ℒ (P : Set V) k) :
    Commute g g' :=
  s.commute_of_log_mem_orthogonalLieSubalgebra (d.truncatedGrading ℒ k) d
    (n := (D.degree P : N)) (by rw [D.ker_normal P, direction_affineSpan])
    ((s.mem_labelSubgroup_iff_log_mem d ℒ).mp hg)
    ((s.mem_labelSubgroup_iff_log_mem d ℒ).mp hg')

/-- With abelian rays, the labels of two KS complexes on a common wall commute, so coincident
walls can be merged without choosing an order. -/
theorem commute_label [HasUniqueDiv N] [IsAbelianRays d ℒ]
    (E : KSComplex s d ℒ C k) (P : C.walls) : Commute (D.label P) (E.label P) :=
  D.commute_of_mem_labelSubgroup P (D.label_mem P) (E.label_mem P)

/-- With abelian rays, wall labels of a KS complex commute when their walls have the same
affine span. -/
theorem commute_label_of_affineSpan_eq [HasUniqueDiv N] [IsAbelianRays d ℒ]
    (P P' : C.walls) (hPP' : affineSpan ℝ (P : Set V) = affineSpan ℝ (P' : Set V)) :
    Commute (D.label P) (D.label P') := by
  have hray : D.wallRay P = D.wallRay P' := s.eq_of_mem_rayDegrees_of_ker_normal_le
    (D.degree_mem_wallRay P) (D.degree_mem_wallRay P')
    (by rw [D.ker_normal P, D.ker_normal P', hPP'])
  exact BCHGroup.commute_of_lie_log_eq_zero (LieSubalgebra.lie_eq_zero_of_mem
    (D.log_label_mem_rayLieSubalgebra P (D.degree_mem_wallRay P))
    (hray ▸ D.log_label_mem_rayLieSubalgebra P' (D.degree_mem_wallRay P')))

end KSComplex

end TauCeti
