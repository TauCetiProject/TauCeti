/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.HolomorphicSphere
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Map
public import TauCeti.Geometry.Manifold.Instances.OnePoint.UnparametrizedMap
public import TauCeti.Topology.ComplexProjectiveSpace.Line.Moduli
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Projectivization.Collinear

/-!
# The moduli spaces of holomorphic lines in complex projective space

The holomorphic spheres `u : S² → CPⁿ⁺¹` of Fubini–Study area `1`, the holomorphic spheres in the
line class, are the lines `[x] ↦ [A x]` of the injective linear maps `A : ℂ² → ℂⁿ⁺²`
(`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_one_iff`). This file identifies
their moduli spaces up to Möbius reparametrization, with and without a marked point, with the
Grassmannian of planes and the point-plane incidence correspondence, and for `CP²` with the dual
projective plane and the point-line incidence correspondence.

* **The moduli space of lines.** `TauCeti.ComplexProjectiveSpace.lineSphereModuli n` is the set of
  unparametrized spheres `[u]` (`TauCeti.UnparametrizedMap`, the orbit space of the nonconstant
  spheres under reparametrization by `PSL(2, ℂ)`) of the holomorphic spheres of area `1`. Its
  points are the classes of the lines `lineNonconstantMap A hA`
  (`TauCeti.ComplexProjectiveSpace.mem_lineSphereModuli_iff`), and every representative of one of
  them is itself a line (`TauCeti.ComplexProjectiveSpace.mk_mem_lineSphereModuli_iff`), since a
  Möbius reparametrization of the line of `A` is the line of `A ∘ g`.
* **The Grassmannian.** The plane `range A` of a line depends only on its image, and determines
  it. So sending `[u]` to its plane is a homeomorphism
  `TauCeti.ComplexProjectiveSpace.lineSphereModuliHomeomorph n` onto the Grassmannian
  `finiteGrassmannian ℂ 2 (n + 2)` of planes of `ℂⁿ⁺²`, and the points of a line are the points of
  its plane
  (`TauCeti.ComplexProjectiveSpace.mem_range_iff_submodule_le_lineSphereModuliHomeomorph`).
  The inverse sends the plane spanned by a frame `(f₀, f₁)` to the line of `(a, b) ↦ a f₀ + b f₁`.
  This line depends continuously on the frame for the compact-open topology, and two frames of
  one plane differ by an element of `GL(2, ℂ)`, which acts on the Riemann sphere through
  `PSL(2, ℂ)`. So the inverse is a continuous bijection from the compact Grassmannian onto the
  moduli space, which is Hausdorff since the reparametrization action is proper
  (`OnePoint.instProperSMulNonconstantMap`). In particular the moduli space of lines is compact
  (`TauCeti.ComplexProjectiveSpace.isCompact_lineSphereModuli`).
* **Marked lines.** The one-marked moduli space of lines
  `TauCeti.ComplexProjectiveSpace.markedLineSphereModuli n` consists of the one-marked
  unparametrized spheres `[u, z]` with `[u]` a line. Sending `[u, z]` to the point `u z` and the
  plane of `[u]` is a homeomorphism onto the incidence correspondence
  `TauCeti.ComplexProjectiveSpace.lineIncidence n` of a point of `CPⁿ⁺¹` and a plane of `ℂⁿ⁺²`
  containing it (`TauCeti.ComplexProjectiveSpace.markedLineSphereModuliHomeomorph`): a marked line
  is determined by its marked point and its plane because lines are injective. The one-marked
  moduli space is compact
  (`TauCeti.ComplexProjectiveSpace.isCompact_markedLineSphereModuli`), swept out by the marked
  lines of the orthonormal frames, and so is the incidence correspondence
  (`TauCeti.ComplexProjectiveSpace.isCompact_lineIncidence`). Two distinct points on the line of a
  plane span that plane (`TauCeti.ComplexProjectiveSpace.coe_eq_sup_of_mem_lineIncidence`).
* **The projective plane.** For `n = 1` the planes of `ℂ³` are the standard lines of `CP²`
  (`TauCeti.ComplexProjectiveSpace.LineModuli`). So the moduli space of holomorphic lines of `CP²`
  is the moduli space of standard lines
  (`TauCeti.ComplexProjectiveSpace.lineSphereModuliLineModuliHomeomorph`), hence the dual
  projective plane (`TauCeti.ComplexProjectiveSpace.lineSphereModuliDualHomeomorph`): a point `p`
  lies on a holomorphic line `u` exactly when `p` is orthogonal to the dual point of `[u]`
  (`TauCeti.ComplexProjectiveSpace.mem_range_iff_orthogonal_lineSphereModuliDualHomeomorph`). The
  one-marked moduli space of lines of `CP²` is the point-line incidence correspondence
  `{(p, L) | p ∈ L}` (`TauCeti.ComplexProjectiveSpace.markedLineSphereModuliIncidenceHomeomorph`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 9 (the moduli spaces of lines in `CP²` and the
  incidence of points and lines).
* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §10 (the lines of
  projective space form a Grassmannian).
-/

public section

noncomputable section

open Function Set Topology
open scoped Manifold MatrixGroups LinearAlgebra.Projectivization TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

attribute [local instance] Complex.finrank_real_complex_fact

variable {n : ℕ} {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ}

/-! ### Lines as nonconstant spheres -/

section Line

/-- **The line of an injective linear map** `A : ℂ² → ℂⁿ⁺²`, `[x] ↦ [A x]`, as a nonconstant
sphere in `CPⁿ⁺¹`. -/
def lineNonconstantMap (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hA : Injective A) :
    NonconstantMap (OnePoint ℂ) (ComplexProjectiveSpace (n + 1)) :=
  ⟨line A hA, (0 : ℂ), OnePoint.infty, (line_injective hA).ne (OnePoint.coe_ne_infty 0)⟩

/-- The line of `A` as a nonconstant sphere is the line of `A`. -/
@[simp]
theorem coe_lineNonconstantMap (hA : Injective A) : ⇑(lineNonconstantMap A hA) = line A hA :=
  (rfl)

/-- The line of `A` as a nonconstant sphere takes the values of the line of `A`. -/
theorem lineNonconstantMap_apply (hA : Injective A) (x : OnePoint ℂ) :
    lineNonconstantMap A hA x = line A hA x :=
  (rfl)

end Line

/-! ### Lines of frames -/

section Frame

/-- The line of a two-frame `f = (f₀, f₁)` of `ℂⁿ⁺²`: the line of `(a, b) ↦ a f₀ + b f₁`. -/
private def frameLine (f : finiteFullRankFrame ℂ 2 (n + 2)) :
    NonconstantMap (OnePoint ℂ) (ComplexProjectiveSpace (n + 1)) :=
  lineNonconstantMap (Fintype.linearCombination ℂ f.val)
    f.property.fintypeLinearCombination_injective

/-- The line of a frame depends continuously on the frame, for the compact-open topology. -/
private theorem continuous_frameLine :
    Continuous (frameLine : finiteFullRankFrame ℂ 2 (n + 2) → _) := by
  -- The map `(f, [v]) ↦ [v₀ f₀ + v₁ f₁]` is continuous on frames times `ℙ¹`, since it is so on
  -- frames times nonzero vectors, and `id × mk'` is an open quotient map.
  have hq : IsOpenQuotientMap (Prod.map id (Projectivization.mk' ℂ) :
      finiteFullRankFrame ℂ 2 (n + 2) × {v : Fin 2 → ℂ // v ≠ 0} → _ × ℙ ℂ (Fin 2 → ℂ)) :=
    IsOpenQuotientMap.id.prodMap Projectivization.isOpenQuotientMap_mk'
  have hG : Continuous fun q : finiteFullRankFrame ℂ 2 (n + 2) × ℙ ℂ (Fin 2 → ℂ) ↦
      Projectivization.map (Fintype.linearCombination ℂ q.1.val)
        q.1.property.fintypeLinearCombination_injective q.2 := by
    refine hq.isQuotientMap.continuous_iff.2 ?_
    have hlin : Continuous fun q : finiteFullRankFrame ℂ 2 (n + 2) × {v : Fin 2 → ℂ // v ≠ 0} ↦
        Fintype.linearCombination ℂ q.1.val q.2.val := by
      simp only [Fintype.linearCombination_apply]
      exact continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)).smul
          ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst))
    refine (Projectivization.continuous_mk hlin fun q ↦ ?_).congr fun q ↦ ?_
    · exact (map_ne_zero_iff _ q.1.property.fintypeLinearCombination_injective).2 q.2.property
    · exact (Projectivization.map_mk _ q.1.property.fintypeLinearCombination_injective _ _).symm
  have hF : Continuous fun q : finiteFullRankFrame ℂ 2 (n + 2) × OnePoint ℂ ↦ frameLine q.1 q.2 :=
    ((homeomorphProjectivization (n + 1)).symm.continuous.comp
      (hG.comp (continuous_fst.prodMk (OnePoint.continuous_equivProjectivization.comp
        continuous_snd)))).congr fun q ↦ (line_apply _ _).symm
  exact continuous_induced_rng.2 (ContinuousMap.curry ⟨_, hF⟩).continuous

/-- Equal linear maps have equal lines. -/
private theorem line_eq_of_eq {B : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ} (hA : Injective A)
    (hB : Injective B) (h : A = B) : line A hA = line B hB := by
  subst h
  rfl

/-- Changing the frame of a plane reparametrizes its line by a Möbius transformation. -/
private theorem exists_frameLine_smul (A : GL (Fin 2) ℂ) (f : finiteFullRankFrame ℂ 2 (n + 2)) :
    ∃ k : PSL(2, ℂ), frameLine (A • f) = k • frameLine f := by
  classical
  -- The new frame is `f ∘ Aᵀ`, and `Aᵀ` acts on the Riemann sphere as an element of `PSL(2, ℂ)`.
  set B : GL (Fin 2) ℂ := (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) A).unop
  have hL : Fintype.linearCombination ℂ (A • f).val =
      Fintype.linearCombination ℂ f.val ∘ₗ Matrix.mulVecLin (B : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine LinearMap.ext fun a ↦ funext fun j ↦ ?_
    simp only [B, finiteFullRankFrame.coe_smul, Fintype.linearCombination_apply, Fin.sum_univ_two,
      Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv, Matrix.mulVecLin_transpose,
      LinearMap.coe_comp, comp_apply, LinearMap.flip_apply, Matrix.vecMulBilin_apply,
      Matrix.vecMul, dotProduct]
    ring
  obtain ⟨k, hk⟩ := Matrix.GeneralLinearGroup.exists_psl_forall_smul_eq_smul B
  refine ⟨k⁻¹, NonconstantMap.ext fun x ↦ ?_⟩
  simp only [frameLine, lineNonconstantMap_apply, NonconstantMap.smul_apply, inv_inv]
  rw [hk, line_apply_smul, line_eq_of_eq _ _ hL]

private theorem frameLine_ofInjective (hA : Injective A) :
    frameLine (finiteFullRankFrame.ofInjective A hA) = lineNonconstantMap A hA :=
  NonconstantMap.ext fun x ↦ by
    rw [frameLine, lineNonconstantMap_apply, lineNonconstantMap_apply,
      line_eq_of_eq _ hA (finiteFullRankFrame.linearCombination_ofInjective hA)]

end Frame

/-! ### The moduli space of lines -/

section Moduli

variable (n) in
/-- **The moduli space of lines of `CPⁿ⁺¹`**: the unparametrized spheres `[u]` of the holomorphic
spheres `u : S² → CPⁿ⁺¹` of Fubini–Study area `1`, the holomorphic spheres in the line class. -/
def lineSphereModuli :
    Set (UnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))) :=
  {x | ∃ u : NonconstantMap (OnePoint ℂ) (ComplexProjectiveSpace (n + 1)), Quotient.mk _ u = x ∧
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin (n + 1) → ℂ)
        (ComplexProjectiveSpace (n + 1))) u ∧
    sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
      (HomotopyGroup.map u.toContinuousMap rfl ⟦riemannSphereSquare⟧) = 1}

/-- The class of a line lies in the moduli space of lines. -/
@[simp]
theorem mk_lineNonconstantMap_mem_lineSphereModuli (hA : Injective A) :
    (Quotient.mk _ (lineNonconstantMap A hA) :
      UnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))) ∈
        lineSphereModuli n :=
  ⟨_, rfl, isPseudoholomorphic_ofComplexManifold_iff.2 (mdifferentiable_line hA),
    sphereIntegral_fubiniStudyForm_eq_one_of_eq_map hA (homeomorphProjectivization_line hA)⟩

/-- **The points of the moduli space of lines are the classes of lines**: the unparametrized
spheres `[x] ↦ [A x]` of the injective linear maps `A : ℂ² → ℂⁿ⁺²`. -/
theorem mem_lineSphereModuli_iff
    {x : UnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))} :
    x ∈ lineSphereModuli n ↔ ∃ (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hA : Injective A),
      Quotient.mk _ (lineNonconstantMap A hA) = x := by
  refine ⟨?_, fun ⟨A, hA, hx⟩ ↦ hx ▸ mk_lineNonconstantMap_mem_lineSphereModuli hA⟩
  rintro ⟨u, rfl, hhol, harea⟩
  obtain ⟨A, hA, hu⟩ := (sphereIntegral_fubiniStudyForm_eq_one_iff hhol).1 harea
  refine ⟨A, hA, congrArg _ (NonconstantMap.ext fun x ↦ ?_)⟩
  rw [lineNonconstantMap_apply, line_apply, ← hu, Homeomorph.symm_apply_apply]

/-- **Every representative of a point of the moduli space of lines is a line.** The class of a
nonconstant sphere `u` lies in the moduli space of lines exactly when `u` is the line
`[x] ↦ [A x]` of an injective linear map `A : ℂ² → ℂⁿ⁺²`. -/
theorem mk_mem_lineSphereModuli_iff
    {u : NonconstantMap (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))} :
    (Quotient.mk _ u :
      UnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))) ∈
        lineSphereModuli n ↔
      ∃ (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hA : Injective A), ⇑u = line A hA := by
  refine ⟨fun h ↦ ?_, fun ⟨A, hA, hu⟩ ↦ ?_⟩
  · obtain ⟨A, hA, hAu⟩ := mem_lineSphereModuli_iff.1 h
    -- `u` is the line of `A` reparametrized by some `g = [s]`, `s ∈ SL(2, ℂ)`.
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hAu)
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective g
    refine ⟨A ∘ₗ Matrix.mulVecLin ((s : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ),
      hA.comp (Matrix.mulVec_injective_of_isUnit (Units.isUnit (s : GL (Fin 2) ℂ))),
      funext fun x ↦ ?_⟩
    rw [← line_apply_smul hA, ← OnePoint.pslMk_smul, ← lineNonconstantMap_apply, ← hg,
      NonconstantMap.smul_apply_smul]
  · convert mk_lineNonconstantMap_mem_lineSphereModuli hA
    exact NonconstantMap.ext fun x ↦ by rw [lineNonconstantMap_apply, hu]

end Moduli

/-! ### The moduli space of lines is the Grassmannian of planes -/

section Grassmannian

/-- The class of the line of a frame, as a continuous map. -/
private def frameLineClass : C(finiteFullRankFrame ℂ 2 (n + 2),
    UnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))) :=
  ⟨fun f ↦ Quotient.mk _ (frameLine f), continuous_quotient_mk'.comp continuous_frameLine⟩

/-- Frames spanning the same plane have the same line, up to reparametrization. -/
private theorem frameLineClass_factorsThrough :
    FactorsThrough (frameLineClass (n := n)) finiteGrassmannian.frameSpan := fun f _ h ↦ by
  obtain ⟨A, rfl⟩ := finiteGrassmannian.frameSpan_eq_frameSpan_iff.1 h
  obtain ⟨k, hk⟩ := exists_frameLine_smul A f
  exact (Quotient.sound (MulAction.orbitRel_apply.2 ⟨k, hk.symm⟩)).symm

/-- The line of the plane spanned by a frame, as an unparametrized sphere. -/
private def grassmannianLine : C(finiteGrassmannian ℂ 2 (n + 2),
    UnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))) :=
  finiteGrassmannian.isQuotientMap_frameSpan.lift
    (f := ⟨finiteGrassmannian.frameSpan, finiteGrassmannian.continuous_frameSpan⟩)
    frameLineClass frameLineClass_factorsThrough

private theorem grassmannianLine_frameSpan (f : finiteFullRankFrame ℂ 2 (n + 2)) :
    grassmannianLine (finiteGrassmannian.frameSpan f) = Quotient.mk _ (frameLine f) :=
  DFunLike.congr_fun (finiteGrassmannian.isQuotientMap_frameSpan.lift_comp
    (f := ⟨finiteGrassmannian.frameSpan, finiteGrassmannian.continuous_frameSpan⟩)
    frameLineClass frameLineClass_factorsThrough) f

private theorem grassmannianLine_injective :
    Injective (grassmannianLine : finiteGrassmannian ℂ 2 (n + 2) → _) := by
  intro W W' h
  obtain ⟨f, rfl⟩ := finiteGrassmannian.frameSpan_surjective W
  obtain ⟨g, rfl⟩ := finiteGrassmannian.frameSpan_surjective W'
  rw [grassmannianLine_frameSpan, grassmannianLine_frameSpan] at h
  -- The two lines differ by a reparametrization, so they have the same image.
  obtain ⟨k, hk⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h)
  have h' : range (frameLine f) = range (frameLine g) := by
    rw [← hk, NonconstantMap.range_smul]
  simp only [frameLine, coe_lineNonconstantMap] at h'
  rw [range_line_eq_range_line_iff, ← finiteGrassmannian.coe_frameSpan_eq_range_linearCombination,
    ← finiteGrassmannian.coe_frameSpan_eq_range_linearCombination] at h'
  exact Subtype.ext h'

private theorem range_grassmannianLine :
    range (grassmannianLine : finiteGrassmannian ℂ 2 (n + 2) → _) = lineSphereModuli n := by
  refine Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨W, rfl⟩
    obtain ⟨f, rfl⟩ := finiteGrassmannian.frameSpan_surjective W
    exact mem_lineSphereModuli_iff.2
      ⟨_, f.property.fintypeLinearCombination_injective, (grassmannianLine_frameSpan f).symm⟩
  · obtain ⟨A, hA, rfl⟩ := mem_lineSphereModuli_iff.1 hx
    exact ⟨_, (grassmannianLine_frameSpan (finiteFullRankFrame.ofInjective A hA)).trans
      (by rw [frameLine_ofInjective])⟩

variable (n) in
/-- **The moduli space of lines of `CPⁿ⁺¹` is the Grassmannian of planes of `ℂⁿ⁺²`**: a line,
as an unparametrized holomorphic sphere of area `1`, is the projectivization of a unique complex
plane. This is a homeomorphism for the quotient topologies of the two spaces. -/
def lineSphereModuliHomeomorph : lineSphereModuli n ≃ₜ finiteGrassmannian ℂ 2 (n + 2) :=
  (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun W ↦ ⟨grassmannianLine W, range_grassmannianLine ▸ mem_range_self W⟩)
      ⟨fun _ _ h ↦ grassmannianLine_injective (congrArg Subtype.val h), fun x ↦ by
        obtain ⟨W, hW⟩ : x.val ∈ range grassmannianLine := by
          rw [range_grassmannianLine]
          exact x.property
        exact ⟨W, Subtype.ext hW⟩⟩)
    (grassmannianLine.continuous.subtype_mk _)).symm

variable (n) in
/-- **The moduli space of lines is compact**, being homeomorphic to the Grassmannian. -/
theorem isCompact_lineSphereModuli : IsCompact (lineSphereModuli n) :=
  isCompact_iff_compactSpace.2 (lineSphereModuliHomeomorph n).symm.compactSpace

private theorem coe_lineSphereModuliHomeomorph_symm (W : finiteGrassmannian ℂ 2 (n + 2)) :
    ((lineSphereModuliHomeomorph n).symm W :
      UnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))) =
        grassmannianLine W :=
  (rfl)

/-- **The plane of a line.** The class of the line of an injective `A : ℂ² → ℂⁿ⁺²` corresponds to
the plane `range A`. -/
@[simp]
theorem coe_lineSphereModuliHomeomorph_mk (hA : Injective A) :
    (lineSphereModuliHomeomorph n ⟨_, mk_lineNonconstantMap_mem_lineSphereModuli hA⟩ :
      Submodule ℂ (Fin (n + 2) → ℂ)) = LinearMap.range A := by
  have h : lineSphereModuliHomeomorph n ⟨_, mk_lineNonconstantMap_mem_lineSphereModuli hA⟩ =
      finiteGrassmannian.frameSpan (finiteFullRankFrame.ofInjective A hA) := by
    refine (lineSphereModuliHomeomorph n).eq_symm_apply.1 (Subtype.ext ?_)
    rw [coe_lineSphereModuliHomeomorph_symm, grassmannianLine_frameSpan, frameLine_ofInjective]
  rw [h, finiteGrassmannian.coe_frameSpan_eq_range_linearCombination,
    finiteFullRankFrame.linearCombination_ofInjective]

/-- **The line of a plane.** The class corresponding to a plane `W` of `ℂⁿ⁺²` is the line of any
injective `A : ℂ² → ℂⁿ⁺²` with range `W`. -/
theorem coe_lineSphereModuliHomeomorph_symm_apply (hA : Injective A)
    {W : finiteGrassmannian ℂ 2 (n + 2)} (hW : (W : Submodule ℂ (Fin (n + 2) → ℂ)) =
      LinearMap.range A) :
    ((lineSphereModuliHomeomorph n).symm W :
      UnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))) =
        Quotient.mk _ (lineNonconstantMap A hA) := by
  rw [(lineSphereModuliHomeomorph n).symm_apply_eq.2 (Subtype.ext
    ((coe_lineSphereModuliHomeomorph_mk hA).trans hW.symm)).symm]

/-- **The points of a line are the points of its plane.** For a representative `u` of a point of
the moduli space of lines, a point `p` of `CPⁿ⁺¹` lies on `u` exactly when the line `p` of
`ℂⁿ⁺²` lies in the plane corresponding to `[u]`. -/
theorem mem_range_iff_submodule_le_lineSphereModuliHomeomorph
    {u : NonconstantMap (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))}
    (hu : Quotient.mk _ u ∈ lineSphereModuli n) (p : ComplexProjectiveSpace (n + 1)) :
    p ∈ range u ↔ (homeomorphProjectivization (n + 1) p).submodule ≤
      (lineSphereModuliHomeomorph n ⟨_, hu⟩ : Submodule ℂ (Fin (n + 2) → ℂ)) := by
  obtain ⟨A, hA, hu'⟩ := mk_mem_lineSphereModuli_iff.1 hu
  have h : (⟨_, hu⟩ : lineSphereModuli n) =
      ⟨_, mk_lineNonconstantMap_mem_lineSphereModuli hA⟩ :=
    Subtype.ext (congrArg (Quotient.mk _) (NonconstantMap.ext (congrFun hu')))
  rw [h, coe_lineSphereModuliHomeomorph_mk, hu', mem_range_line_iff]

end Grassmannian

/-! ### The one-marked moduli space of lines -/

section Marked

variable (n) in
/-- **The one-marked moduli space of lines of `CPⁿ⁺¹`**: the one-marked unparametrized spheres
`[u, z]` whose sphere `[u]` is a line. -/
def markedLineSphereModuli :
    Set (MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))) :=
  MarkedUnparametrizedMap.forget ⁻¹' lineSphereModuli n

/-- A one-marked sphere lies in the one-marked moduli space of lines exactly when its sphere is a
line. -/
theorem mem_markedLineSphereModuli_iff
    {x : MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))} :
    x ∈ markedLineSphereModuli n ↔ x.forget ∈ lineSphereModuli n := by
  rw [markedLineSphereModuli, Set.mem_preimage]

/-- The class of `(u, z)` lies in the one-marked moduli space of lines exactly when `[u]` is a
line. -/
@[simp]
theorem mk_mem_markedLineSphereModuli_iff
    {u : NonconstantMap (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))} {z : OnePoint ℂ} :
    (Quotient.mk _ (u, z) :
      MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))) ∈
        markedLineSphereModuli n ↔ Quotient.mk _ u ∈ lineSphereModuli n := by
  rw [markedLineSphereModuli, Set.mem_preimage, MarkedUnparametrizedMap.forget_mk]

variable (n) in
/-- **The incidence correspondence of `CPⁿ⁺¹`**: the pairs `(p, W)` of a point `p` of `CPⁿ⁺¹` and
a plane `W` of `ℂⁿ⁺²` containing the line `p`, that is, of a point and a line of `CPⁿ⁺¹` through
it. -/
def lineIncidence : Set (ComplexProjectiveSpace (n + 1) × finiteGrassmannian ℂ 2 (n + 2)) :=
  {x | (homeomorphProjectivization (n + 1) x.1).submodule ≤ x.2.val}

/-- A pair `(p, W)` lies in the incidence correspondence exactly when the line `p` lies in `W`. -/
@[simp]
theorem mem_lineIncidence_iff
    {x : ComplexProjectiveSpace (n + 1) × finiteGrassmannian ℂ 2 (n + 2)} :
    x ∈ lineIncidence n ↔ (homeomorphProjectivization (n + 1) x.1).submodule ≤ x.2.val :=
  Iff.rfl

/-- **The plane of a line through two distinct points.** If two distinct points `p` and `q` of
`CPⁿ⁺¹` lie on the line of a plane `W`, then `W` is the plane spanned by their lines. -/
theorem coe_eq_sup_of_mem_lineIncidence {W : finiteGrassmannian ℂ 2 (n + 2)}
    {p q : ComplexProjectiveSpace (n + 1)} (hpq : p ≠ q) (hp : (p, W) ∈ lineIncidence n)
    (hq : (q, W) ∈ lineIncidence n) :
    (W : Submodule ℂ (Fin (n + 2) → ℂ)) =
      (homeomorphProjectivization (n + 1) p).submodule ⊔
        (homeomorphProjectivization (n + 1) q).submodule :=
  (Submodule.eq_of_le_of_finrank_le
    (sup_le ((mem_lineIncidence_iff (x := (p, W))).1 hp)
      ((mem_lineIncidence_iff (x := (q, W))).1 hq)) (by
    rw [W.property, Projectivization.finrank_submodule_sup_submodule
      ((homeomorphProjectivization (n + 1)).injective.ne hpq)])).symm

/-- The marked lines of frames sweep out the one-marked moduli space of lines. -/
private theorem markedLineSphereModuli_eq_range :
    markedLineSphereModuli n = range fun q : finiteOrthonormalFrame ℂ 2 (n + 2) × OnePoint ℂ ↦
      (Quotient.mk _ (frameLine q.1.toFullRankFrame, q.2) :
        MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))) := by
  refine Set.ext fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · induction x using Quotient.inductionOn with | h q => ?_
    obtain ⟨u, z⟩ := q
    rw [mk_mem_markedLineSphereModuli_iff, ← range_grassmannianLine] at hx
    obtain ⟨W, hW⟩ := hx
    obtain ⟨f, rfl⟩ := finiteGrassmannian.frameSpan_toFullRankFrame_surjective W
    rw [grassmannianLine_frameSpan] at hW
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hW)
    refine ⟨(f, g • z), Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, ?_⟩)⟩
    simp [hg]
  · rintro ⟨⟨f, z⟩, rfl⟩
    rw [mk_mem_markedLineSphereModuli_iff, ← range_grassmannianLine]
    exact ⟨_, grassmannianLine_frameSpan _⟩

variable (n) in
/-- **The one-marked moduli space of lines is compact**: it is swept out by the marked lines of
the orthonormal frames. -/
theorem isCompact_markedLineSphereModuli : IsCompact (markedLineSphereModuli n) := by
  rw [markedLineSphereModuli_eq_range]
  exact isCompact_range (continuous_quotient_mk'.comp
    (((continuous_frameLine.comp finiteOrthonormalFrame.continuous_toFullRankFrame).comp
      continuous_fst).prodMk continuous_snd))

/-- The evaluation of a one-marked line together with the plane of the line. -/
private def markedLineMap (x : markedLineSphereModuli n) :
    ComplexProjectiveSpace (n + 1) × finiteGrassmannian ℂ 2 (n + 2) :=
  (x.val.eval,
    lineSphereModuliHomeomorph n ⟨x.val.forget, mem_markedLineSphereModuli_iff.1 x.property⟩)

private theorem continuous_markedLineMap : Continuous (markedLineMap (n := n)) :=
  (MarkedUnparametrizedMap.continuous_eval.comp continuous_subtypeVal).prodMk
    ((lineSphereModuliHomeomorph n).continuous.comp
      ((MarkedUnparametrizedMap.continuous_forget.comp continuous_subtypeVal).subtype_mk _))

/-- A one-marked line is determined by its marked point and the plane of its line. -/
private theorem markedLineMap_mk {u : NonconstantMap (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))}
    {z : OnePoint ℂ} (h : Quotient.mk _ (u, z) ∈ markedLineSphereModuli n) :
    markedLineMap ⟨_, h⟩ =
      (u z,
        lineSphereModuliHomeomorph n ⟨Quotient.mk _ u, mk_mem_markedLineSphereModuli_iff.1 h⟩) :=
  Prod.ext_iff.2 ⟨MarkedUnparametrizedMap.eval_mk u z,
    congrArg (lineSphereModuliHomeomorph n) (Subtype.ext (MarkedUnparametrizedMap.forget_mk u z))⟩

private theorem markedLineMap_mem (x : markedLineSphereModuli n) :
    markedLineMap x ∈ lineIncidence n := by
  obtain ⟨x, hx⟩ := x
  induction x using Quotient.inductionOn with | h q => ?_
  obtain ⟨u, z⟩ := q
  rw [markedLineMap_mk, mem_lineIncidence_iff,
    ← mem_range_iff_submodule_le_lineSphereModuliHomeomorph]
  exact mem_range_self z

private theorem markedLineMap_injective : Injective (markedLineMap (n := n)) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  induction x using Quotient.inductionOn with | h q => ?_
  induction y using Quotient.inductionOn with | h q' => ?_
  obtain ⟨u, z⟩ := q
  obtain ⟨v, w⟩ := q'
  rw [markedLineMap_mk, markedLineMap_mk, Prod.mk.injEq] at h
  obtain ⟨huv, hW⟩ := h
  -- The two lines agree up to a reparametrization `g`, which then carries `w` to `z`, since
  -- lines are injective.
  have hcl := congrArg Subtype.val ((lineSphereModuliHomeomorph n).injective hW)
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hcl)
  obtain ⟨A, hA, hv⟩ := mk_mem_lineSphereModuli_iff.1 (mk_mem_markedLineSphereModuli_iff.1 hy)
  have hzw : g⁻¹ • z = w := by
    apply (line_injective hA)
    rw [← hv, ← huv, ← hg, NonconstantMap.smul_apply]
  refine Subtype.ext (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, ?_⟩))
  simp [hg, ← hzw]

private theorem markedLineMap_surjective (y : lineIncidence n) :
    ∃ x, markedLineMap x = y.val := by
  obtain ⟨⟨p, W⟩, hy⟩ := y
  obtain ⟨f, rfl⟩ := finiteGrassmannian.frameSpan_surjective W
  have hf := f.property.fintypeLinearCombination_injective
  rw [mem_lineIncidence_iff, finiteGrassmannian.coe_frameSpan_eq_range_linearCombination,
    ← mem_range_line_iff hf] at hy
  obtain ⟨z, rfl⟩ := hy
  refine ⟨⟨Quotient.mk _ (lineNonconstantMap _ hf, z),
    mk_mem_markedLineSphereModuli_iff.2 (mk_lineNonconstantMap_mem_lineSphereModuli hf)⟩, ?_⟩
  rw [markedLineMap_mk, lineNonconstantMap_apply, Prod.mk.injEq]
  exact ⟨rfl, Subtype.ext ((coe_lineSphereModuliHomeomorph_mk hf).trans
    (finiteGrassmannian.coe_frameSpan_eq_range_linearCombination f).symm)⟩

variable (n) in
/-- **The one-marked moduli space of lines of `CPⁿ⁺¹` is the incidence correspondence**: the
evaluation `[u, z] ↦ u z` together with the plane of the line `[u]` is a homeomorphism onto the
pairs of a point of `CPⁿ⁺¹` and a plane of `ℂⁿ⁺²` containing it. -/
def markedLineSphereModuliHomeomorph : markedLineSphereModuli n ≃ₜ lineIncidence n :=
  haveI := isCompact_iff_compactSpace.1 (isCompact_markedLineSphereModuli n)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x ↦ ⟨markedLineMap x, markedLineMap_mem x⟩)
      ⟨fun _ _ h ↦ markedLineMap_injective (congrArg Subtype.val h),
        fun y ↦ (markedLineMap_surjective y).imp fun _ h ↦ Subtype.ext h⟩)
    (continuous_markedLineMap.subtype_mk _)

variable (n) in
/-- **The incidence correspondence of `CPⁿ⁺¹` is compact**, being homeomorphic to the one-marked
moduli space of lines. -/
theorem isCompact_lineIncidence : IsCompact (lineIncidence n) :=
  haveI := isCompact_iff_compactSpace.1 (isCompact_markedLineSphereModuli n)
  isCompact_iff_compactSpace.2 (markedLineSphereModuliHomeomorph n).compactSpace

variable (n) in
/-- The incidence correspondence of `CPⁿ⁺¹` is closed. -/
theorem isClosed_lineIncidence : IsClosed (lineIncidence n) :=
  (isCompact_lineIncidence n).isClosed

/-- The point of a one-marked line `[u, z]` in the incidence correspondence is its evaluation
`u z` together with the plane of the line `[u]`. -/
@[simp]
theorem coe_markedLineSphereModuliHomeomorph_apply (x : markedLineSphereModuli n) :
    (markedLineSphereModuliHomeomorph n x :
      ComplexProjectiveSpace (n + 1) × finiteGrassmannian ℂ 2 (n + 2)) =
        (x.val.eval,
          lineSphereModuliHomeomorph n
            ⟨x.val.forget, mem_markedLineSphereModuli_iff.1 x.property⟩) :=
  (rfl)

/-- **The marked line of a point of the incidence correspondence.** For a plane `W = range A`
of `ℂⁿ⁺²` and a point `line A hA z` of its line, the one-marked line corresponding to the pair is
the line of `A` marked at `z`. -/
theorem coe_markedLineSphereModuliHomeomorph_symm_apply (hA : Injective A) (z : OnePoint ℂ)
    {W : finiteGrassmannian ℂ 2 (n + 2)}
    (hW : (W : Submodule ℂ (Fin (n + 2) → ℂ)) = LinearMap.range A)
    (h : (line A hA z, W) ∈ lineIncidence n) :
    ((markedLineSphereModuliHomeomorph n).symm ⟨_, h⟩ :
      MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))) =
        Quotient.mk _ (lineNonconstantMap A hA, z) := by
  have hmem : (Quotient.mk _ (lineNonconstantMap A hA, z) :
      MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))) ∈
        markedLineSphereModuli n :=
    mk_mem_markedLineSphereModuli_iff.2 (mk_lineNonconstantMap_mem_lineSphereModuli hA)
  have hx : markedLineSphereModuliHomeomorph n ⟨_, hmem⟩ = ⟨_, h⟩ :=
    Subtype.ext ((markedLineMap_mk hmem).trans (Prod.ext_iff.2
      ⟨rfl, Subtype.ext ((coe_lineSphereModuliHomeomorph_mk hA).trans hW.symm)⟩))
  rw [← hx, Homeomorph.symm_apply_apply]

end Marked

/-! ### Lines of `CP²` and the dual projective plane -/

section ProjectivePlane

/-- **The moduli space of holomorphic lines of `CP²` is the moduli space of standard lines**: an
unparametrized holomorphic sphere of area `1` in `CP²` is a standard line, and the points of the
sphere are the points of that line. -/
def lineSphereModuliLineModuliHomeomorph : lineSphereModuli 1 ≃ₜ LineModuli :=
  (lineSphereModuliHomeomorph 1).trans LineModuli.grassmannianHomeomorph.symm

/-- The standard line of the class of a holomorphic line `u` of `CP²` is the image of `u`. -/
theorem mem_range_iff_mem_lineSphereModuliLineModuliHomeomorph
    {u : NonconstantMap (OnePoint ℂ) (ComplexProjectiveSpace 2)}
    (hu : Quotient.mk _ u ∈ lineSphereModuli 1) (p : ComplexProjectiveSpace 2) :
    p ∈ range u ↔ p ∈ lineSphereModuliLineModuliHomeomorph ⟨_, hu⟩ := by
  rw [mem_range_iff_submodule_le_lineSphereModuliHomeomorph hu, LineModuli.mem_iff_submodule_le,
    lineSphereModuliLineModuliHomeomorph, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]

/-- **The moduli space of lines of `CP²` is the dual projective plane**: the line class of a
holomorphic line `u` of `CP²` is the point `[w]` of the dual plane for which the image of `u` is
`{[v] | w ⬝ᵥ v = 0}` (`mem_range_iff_orthogonal_lineSphereModuliDualHomeomorph`). -/
def lineSphereModuliDualHomeomorph : lineSphereModuli 1 ≃ₜ ℙ ℂ (Fin 3 → ℂ) :=
  lineSphereModuliLineModuliHomeomorph.trans LineModuli.dualHomeomorph

/-- **Point-line incidence for holomorphic lines of `CP²`**: a point `p` lies on a holomorphic line
`u` exactly when `p` is orthogonal to the dual point of `[u]` for the bilinear dot product. -/
theorem mem_range_iff_orthogonal_lineSphereModuliDualHomeomorph
    {u : NonconstantMap (OnePoint ℂ) (ComplexProjectiveSpace 2)}
    (hu : Quotient.mk _ u ∈ lineSphereModuli 1) (p : ComplexProjectiveSpace 2) :
    p ∈ range u ↔
      (homeomorphProjectivization 2 p).orthogonal (lineSphereModuliDualHomeomorph ⟨_, hu⟩) := by
  rw [mem_range_iff_mem_lineSphereModuliLineModuliHomeomorph hu, LineModuli.mem_iff,
    lineSphereModuliDualHomeomorph, Homeomorph.trans_apply]

/-- **The one-marked moduli space of lines of `CP²` is the point-line incidence correspondence**:
`[u, z] ↦ (u z, [u])` is a homeomorphism onto the pairs of a point of `CP²` and a standard line
through it. -/
def markedLineSphereModuliIncidenceHomeomorph :
    markedLineSphereModuli 1 ≃ₜ {x : ComplexProjectiveSpace 2 × LineModuli | x.1 ∈ x.2} :=
  (markedLineSphereModuliHomeomorph 1).trans <|
    ((Homeomorph.refl _).prodCongr LineModuli.grassmannianHomeomorph.symm).subtype fun x ↦ by
      simp [LineModuli.mem_iff_submodule_le]

/-- The point of a one-marked line `[u, z]` of `CP²` in the incidence correspondence is its
evaluation `u z` together with the standard line of `[u]`. -/
@[simp]
theorem coe_markedLineSphereModuliIncidenceHomeomorph_apply (x : markedLineSphereModuli 1) :
    (markedLineSphereModuliIncidenceHomeomorph x : ComplexProjectiveSpace 2 × LineModuli) =
      (x.val.eval,
        lineSphereModuliLineModuliHomeomorph
          ⟨x.val.forget, mem_markedLineSphereModuli_iff.1 x.property⟩) :=
  (rfl)

end ProjectivePlane

end TauCeti.ComplexProjectiveSpace
