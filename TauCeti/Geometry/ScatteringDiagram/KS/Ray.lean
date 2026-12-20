/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Ray.Abelian
public import TauCeti.Geometry.ScatteringDiagram.KS.Basic
import TauCeti.LinearAlgebra.Dual.Lemmas
public import TauCeti.Algebra.PositiveDegrees.Ray.Commensurable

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

section Rational

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- The kernel of any degree normal is a rational polyhedron. -/
theorem isRationalNormalPolyhedron_ker_normal (n : N) :
    IsRationalNormalPolyhedron h (LinearMap.ker (s.normal n) : Set V) := by
  let := h.finiteDimensional
  let ℓ : V →L[ℝ] ℝ := ⟨s.normal n, (s.normal n).continuous_of_finiteDimensional⟩
  have hℓ : Toric.IsRationalFunctional h ℓ.toLinearMap := by
    have heq : ℓ.toLinearMap = h.realCharacter (AddMonoidHom.eval n) :=
      s.normal_eq_realCharacter n
    rw [heq]
    exact Toric.IsRationalFunctional.realCharacter h (AddMonoidHom.eval n).toIntLinearMap
  exact isRationalNormalPolyhedron_setOf_eq_const ℓ hℓ 0

end Rational

variable {d : PositiveDegrees N}

/-- Degrees on two supported rays whose normals have nested kernels lie on the same ray. -/
theorem eq_of_mem_rayDegrees_of_ker_normal_le [HasUniqueDiv N] {v w : SupportedRay d}
    {n m : N} (hn : n ∈ v.rayDegrees) (hm : m ∈ w.rayDegrees)
    (hker : LinearMap.ker (s.normal n) ≤ LinearMap.ker (s.normal m)) : v = w := by
  obtain ⟨a, b, ha, -, hab⟩ := s.exists_nsmul_eq_nsmul_of_ker_normal_le d
    (SupportedRay.mem_rayDegrees.mp hn).1 (SupportedRay.mem_rayDegrees.mp hm).1
    (SupportedRay.ne_zero_of_mem_rayDegrees hm) hker
  apply SupportedRay.eq_of_nsmul_mem_rayDegrees (m := n) (p := 1) (q := b)
  · simpa using hn
  · rw [← hab]
    exact SupportedRay.nsmul_mem_rayDegrees hm ha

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

private theorem orthogonalLieSubalgebra_le_of_forall_mem_monoid
    [IsPositiveGrading d ℒ] {σ : Set V} {K : LieSubalgebra R L}
    (H : ∀ m ∈ d.monoid, m ≠ 0 → (∀ θ ∈ σ, s.evaluation θ m = 0) → ℒ m ≤ K.toSubmodule) :
    orthogonalLieSubalgebra ℒ (s.evaluation '' σ) ≤ K := by
  rw [orthogonalLieSubalgebra_le_iff]
  intro m hm
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hm
  by_cases hm0 : m ∉ d.monoid ∨ m = 0
  · rw [IsPositiveGrading.eq_bot (d := d) (ℒ := ℒ) m hm0]; exact bot_le
  simp only [not_or, not_not] at hm0
  exact H m hm0.1 hm0.2 hm

/-- If the vector span of `σ` contains the kernel of the normal of a degree on a supported ray,
the Lie algebra orthogonal to `σ` is the Lie algebra of that ray. -/
theorem orthogonalLieSubalgebra_eq_rayLieSubalgebra
    [HasUniqueDiv N] [IsPositiveGrading d ℒ]
    {σ : Set V} {w : SupportedRay d} {n : N} (hn : n ∈ w.rayDegrees)
    (hσ : ∀ θ ∈ σ, s.evaluation θ n = 0)
    (hker : LinearMap.ker (s.normal n) ≤ vectorSpan ℝ σ) :
    orthogonalLieSubalgebra ℒ (s.evaluation '' σ) = rayLieSubalgebra ℒ w := by
  refine le_antisymm ?_ (s.rayLieSubalgebra_le_orthogonalLieSubalgebra ℒ hn hσ)
  refine s.orthogonalLieSubalgebra_le_of_forall_mem_monoid ℒ (d := d) fun m hmem hm0 hm => ?_
  obtain ⟨_, b, -, hb, hab⟩ := s.exists_nsmul_eq_nsmul_of_ker_normal_le d
    (SupportedRay.mem_rayDegrees.mp hn).1 hmem hm0 (hker.trans (s.vectorSpan_le_ker_normal hm))
  exact le_rayLieSubalgebra ℒ (SupportedRay.mem_rayDegrees_of_nsmul_eq_nsmul hn hmem hb hab)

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
      rw [eq_bot_iff]
      exact s.orthogonalLieSubalgebra_le_of_forall_mem_monoid ℒ (d := d)
        fun m hmem hm0 hm => (hex ⟨m, hmem, hm0, hm⟩).elim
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

/-- The ray of a wall is determined by membership of its coorienting degree. -/
theorem wallRay_eq_of_mem_rayDegrees [HasUniqueDiv N] (P : C.walls) {w : SupportedRay d}
    (hw : (D.degree P : N) ∈ w.rayDegrees) : D.wallRay P = w :=
  SupportedRay.eq_of_mem_rayDegrees (D.degree_mem_wallRay P) hw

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
theorem labelSubgroup_eq_rayLieSubalgebra_bchSubgroup [HasUniqueDiv N] (P : C.walls)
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

private theorem pos_iff_of_ker_le {W : Type*} [AddCommGroup W] [Module ℝ W]
    {f g : W →ₗ[ℝ] ℝ} {r : W} (v : W) (hf : 0 < f r) (hg : 0 < g r)
    (h : f.ker ≤ g.ker) : 0 < f v ↔ 0 < g v := by
  rw [← mul_pos_iff_of_pos_left hg,
    ← Module.Dual.mul_apply_eq_mul_apply_of_ker_le_ker h r v, mul_pos_iff_of_pos_left hf]

/-- Equal nonidentity wall labels have coorientations with the same sign on every vector, even
when the walls belong to different complexes. -/
theorem normal_pos_iff_of_label_eq {C' : FinitePolyhedralComplex h} (E : KSComplex s d ℒ C' k)
    (P : C.walls) (Q : C'.walls) (hne : D.label P ≠ 1)
    (heq : D.label P = E.label Q) (v : V) :
    0 < s.normal (D.degree P) v ↔ 0 < s.normal (E.degree Q) v := by
  have hlog : BCHGroup.log (D.label P) ≠ 0 := fun hz =>
    hne (BCHGroup.log.injective (hz.trans BCHGroup.log_one.symm))
  classical
  obtain ⟨m, hmem⟩ :=
    (DirectSum.support_decompose_nonempty_iff (d.truncatedGrading ℒ k)).mpr hlog
  have hm := (DirectSum.mem_support_decompose_iff _).mp hmem
  have hm_pos : m ∈ d.monoid ∧ m ≠ 0 := by
    by_contra hnot
    have hbot := IsPositiveGrading.eq_bot (d := d) (ℒ := d.truncatedGrading ℒ k) m
      ((not_and_or.mp hnot).imp_right not_not.mp)
    have hx := (DirectSum.decompose (d.truncatedGrading ℒ k) (BCHGroup.log (D.label P)) m).property
    simp only [hbot, Submodule.mem_bot] at hx
    exact hm hx
  have hker {C'' : FinitePolyhedralComplex h} (F : KSComplex s d ℒ C'' k) (R' : C''.walls)
      (hR : D.label P = F.label R') :
      LinearMap.ker (s.normal (F.degree R')) ≤ LinearMap.ker (s.normal m) := by
    rw [F.ker_normal R', direction_affineSpan]
    exact s.vectorSpan_le_ker_normal fun x hx => by
      by_contra hne0
      exact hm ((s.mem_labelSubgroup_iff d ℒ).mp (hR ▸ F.label_mem R') x hx m hne0)
  have hdm := s.normal_degreePoint_pos d hm_pos.1 hm_pos.2
  exact (pos_iff_of_ker_le v (D.normal_degreePoint_pos P) hdm (hker D P rfl)).trans
    (pos_iff_of_ker_le v (E.normal_degreePoint_pos Q) hdm (hker E Q heq)).symm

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
