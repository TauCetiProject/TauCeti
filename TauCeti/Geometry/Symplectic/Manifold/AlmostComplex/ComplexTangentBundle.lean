/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
public import TauCeti.Topology.VectorBundle.Complex.Structure
public import TauCeti.Topology.VectorBundle.Contractible
public import TauCeti.Topology.VectorBundle.Pullback.Hom
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# The tangent bundle of an almost complex manifold as a complex vector bundle

An almost complex structure `J` of any regularity `n` (in particular a continuous one) on a manifold
`M` modelled on a real normed space `E` is a continuous complex structure on the tangent bundle
(`TauCeti.ContMDiffAlmostComplexStructure.toContinuousComplexStructure`); a smooth almost complex
structure `J` is covered through `J.toContMDiff n`. Hence, when `E` is finite-dimensional, the
tangent spaces, with `J` as multiplication by `i`, form a complex vector bundle
`J.toContinuousComplexStructure.Fiber` over `M`, with model fibre any finite-dimensional complex
normed space `G` with `finrank ℝ E = 2 * finrank ℂ G`
(`TauCeti.Bundle.ContinuousComplexStructure.vectorPrebundle`), and its total space is the tangent
bundle (`TauCeti.Bundle.ContinuousComplexStructure.totalSpaceHomeomorph`). When `J` is of class
`C^n`, it is a `C^n` section of the endomorphism bundle of the tangent bundle
(`TauCeti.ContMDiffAlmostComplexStructure.contMDiff_toContinuousComplexStructure`), so the
underlying real bundle of this complex vector bundle is `C^n`
(`TauCeti.ContMDiffAlmostComplexStructure.contMDiffVectorBundle_fiber`).

Along a continuous map `f` from a contractible paracompact R₁ space, for instance a disc, this
complex vector bundle has a frame: real-linear isomorphisms `G ≃ T_(f y) M`, continuous into the
tangent bundle, carrying multiplication by `i` to `J`
(`TauCeti.ContMDiffAlmostComplexStructure.exists_continuous_frame`). Conversely, a real-linear
isomorphism `G ≃ T_b M` carrying multiplication by `i` to `J` is a complex-linear isomorphism onto
the fibre of this complex vector bundle at `b`
(`TauCeti.ContMDiffAlmostComplexStructure.complexFrame`); families of them along a map are
continuous when the real frames are, also when read along a reparametrization
(`TauCeti.ContMDiffAlmostComplexStructure.continuous_complexFrame_comp`). Two such frames along a
map differ by a
continuous family of complex automorphisms of `G`
(`TauCeti.SmoothAlmostComplexStructure.exists_continuous_complex_frame_change`), and so do two
frames complex linear for the same family of complex structures, which may depend on a parameter
and not only on the point (`TauCeti.exists_continuous_complex_frame_change_of_intertwine`).

More generally, complex structures `K y` on the tangent spaces along a continuous map `g`, forming
a continuous map into the endomorphism bundle, are a continuous complex structure on the pullback
`g^* TM` (`TauCeti.pullbackContinuousComplexStructure`), and continuous frames of the resulting
complex vector bundle are continuous frames of the tangent spaces along `g` complex linear for `K`
(`TauCeti.exists_continuous_frame_of_pullbackContinuousComplexStructure`). This is how frames
of complex vector bundles over a cylinder or a pair of pants give frames along maps of them.

For a symplectic manifold with a compatible almost complex structure this is the complex vector
bundle `(TM, J)` whose first Chern class is the first Chern class of `M`; its pairing with spheres
is the Chern number entering the grading of capped Hamiltonian Floer theory.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 2.1.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.ContMDiffAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ∞}

/-- An almost complex structure of any regularity, as a continuous complex structure on the tangent
bundle. -/
def toContinuousComplexStructure (J : ContMDiffAlmostComplexStructure I n M) :
    Bundle.ContinuousComplexStructure E (TangentSpace I : M → Type _) where
  toFun := J.toEndomorphism
  comp_self := J.square_neg
  continuous := J.toEndomorphism.contMDiff.continuous

@[simp]
theorem toContinuousComplexStructure_apply (J : ContMDiffAlmostComplexStructure I n M) (x : M)
    (v : TangentSpace I x) : J.toContinuousComplexStructure x v = J x v := (rfl)

/-- The pointwise almost complex structures of `J.toContinuousComplexStructure`, which give the
complex structures of its fibres, are those of `J`. -/
@[simp]
theorem toContinuousComplexStructure_almostComplexStructureAt
    (J : ContMDiffAlmostComplexStructure I n M) (x : M) :
    J.toContinuousComplexStructure.almostComplexStructureAt x = J.almostComplexStructureAt x := by
  ext v
  rw [Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply,
    toContinuousComplexStructure_apply, almostComplexStructureAt_apply]

/-- An almost complex structure of class `C^n`, as a continuous complex structure on the tangent
bundle, is a `C^n` section of the endomorphism bundle of the tangent bundle. -/
theorem contMDiff_toContinuousComplexStructure (J : ContMDiffAlmostComplexStructure I n M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n fun x ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
        (J.toContinuousComplexStructure x) :=
  J.toEndomorphism.contMDiff.congr fun x ↦
    congrArg _ <| ContinuousLinearMap.ext (J.toContinuousComplexStructure_apply x)

/-- **The tangent bundle of a `C^n` almost complex manifold is a `C^n` complex vector bundle.**
For an almost complex structure `J` of class `C^n`, the tangent spaces with `J` as multiplication by
`i` form a complex vector bundle, with model fibre `G`, whose underlying real bundle is `C^n`. -/
theorem contMDiffVectorBundle_fiber [FiniteDimensional ℝ E] (G : Type*) [NormedAddCommGroup G]
    [NormedSpace ℂ G] [FiniteDimensional ℂ G] [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
    (J : ContMDiffAlmostComplexStructure I n M) :
    let := VectorBundle.restrictScalars ℝ ℂ G J.toContinuousComplexStructure.Fiber
    ContMDiffVectorBundle n G J.toContinuousComplexStructure.Fiber I := by
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  exact J.toContinuousComplexStructure.contMDiffVectorBundle_fiber G
    J.contMDiff_toContinuousComplexStructure


section Frame

variable [FiniteDimensional ℝ E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [FiniteDimensional ℂ G] {Y : Type*} [TopologicalSpace Y] {f : Y → M}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G] in
/-- A real-linear isomorphism `χ : G ≃ T_b M` carrying multiplication by `i` to `J`, as a
complex-linear isomorphism onto the fibre at `b` of the complex vector bundle `(TM, J)`. -/
def complexFrame (J : ContMDiffAlmostComplexStructure I n M) {b : M}
    (χ : G ≃L[ℝ] TangentSpace I b) (hχ : ∀ v, χ (Complex.I • v) = J b (χ v)) :
    G ≃L[ℂ] J.toContinuousComplexStructure.Fiber b :=
  (χ.trans (J.toContinuousComplexStructure.fiberEquiv b).symm).complexOfMapISmul fun v ↦
    (J.toContinuousComplexStructure.fiberEquiv b).injective <| by
      rw [Bundle.ContinuousComplexStructure.fiberEquiv_I_smul, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply, hχ, toContinuousComplexStructure_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G] in
/-- The complex frame `J.complexFrame χ hχ` is `χ`, followed by the identification of `T_b M` with
the fibre of `(TM, J)` at `b`. -/
@[simp]
theorem complexFrame_apply (J : ContMDiffAlmostComplexStructure I n M) {b : M}
    (χ : G ≃L[ℝ] TangentSpace I b) (hχ : ∀ v, χ (Complex.I • v) = J b (χ v)) (v : G) :
    J.complexFrame χ hχ v = (J.toContinuousComplexStructure.fiberEquiv b).symm (χ v) :=
  ContinuousLinearEquiv.complexOfMapISmul_apply _ _ v

/-- The complex frame `J.complexFrame χ hχ` is `χ`, read in the tangent bundle. -/
theorem totalSpaceHomeomorph_mk_complexFrame (J : ContMDiffAlmostComplexStructure I n M)
    [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)] {b : M} (χ : G ≃L[ℝ] TangentSpace I b)
    (hχ : ∀ v, χ (Complex.I • v) = J b (χ v)) (v : G) :
    J.toContinuousComplexStructure.totalSpaceHomeomorph G
      (TotalSpace.mk' G b (J.complexFrame χ hχ v)) = (⟨b, χ v⟩ : TangentBundle I M) := by
  rw [Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_apply, complexFrame_apply,
    ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G] in
/-- Complex frames take the same value in the total space of `(TM, J)` wherever the real frames
they come from take the same value in the tangent bundle. -/
theorem mk_complexFrame_eq_mk_complexFrame (J : ContMDiffAlmostComplexStructure I n M)
    {b b' : M} {χ : G ≃L[ℝ] TangentSpace I b} {χ' : G ≃L[ℝ] TangentSpace I b'}
    (hχ : ∀ v, χ (Complex.I • v) = J b (χ v)) (hχ' : ∀ v, χ' (Complex.I • v) = J b' (χ' v))
    {v v' : G} (h : (⟨b, χ v⟩ : TangentBundle I M) = ⟨b', χ' v'⟩) :
    TotalSpace.mk' G b (J.complexFrame χ hχ v) =
      TotalSpace.mk' G b' (J.complexFrame χ' hχ' v') := by
  obtain rfl : b = b' := congrArg TotalSpace.proj h
  rw [complexFrame_apply, complexFrame_apply, TotalSpace.mk_inj.1 h]

/-- A family of complex frames along a map `f` is continuous into the total space of `(TM, J)`
when the real frames it comes from are continuous into the tangent bundle. -/
theorem continuous_complexFrame (J : ContMDiffAlmostComplexStructure I n M)
    [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)] {χ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hχ : Continuous fun q : Y × G ↦ (⟨f q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχJ : ∀ y v, χ y (Complex.I • v) = J (f y) (χ y v)) :
    Continuous fun q : Y × G ↦
      TotalSpace.mk' G (f q.1) (J.complexFrame (χ q.1) (hχJ q.1) q.2) :=
  (J.toContinuousComplexStructure.continuous_totalSpaceMk_fiberEquiv_symm G hχ).congr fun q ↦ by
    rw [complexFrame_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G] in
/-- Complex frames at a point from real frames `χ = χ' ∘ k` differ by `k`. -/
theorem complexFrame_trans_complexFrame_symm (J : ContMDiffAlmostComplexStructure I n M) {b : M}
    {χ χ' : G ≃L[ℝ] TangentSpace I b} (hχ : ∀ v, χ (Complex.I • v) = J b (χ v))
    (hχ' : ∀ v, χ' (Complex.I • v) = J b (χ' v)) {k : G ≃L[ℂ] G} (h : ∀ v, χ v = χ' (k v)) :
    (J.complexFrame χ hχ).trans (J.complexFrame χ' hχ').symm = k := by
  ext v
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_eq, complexFrame_apply,
    complexFrame_apply, h]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G] in
/-- A real frame of `T_b M` complex linear for `J`, read as a frame of `T_b' M` at a point `b'`
equal to `b`, is complex linear for `J` there.

The frame is read at `b'` by type ascription, with no transport along `hb`: this relies on
`TangentSpace I b` and `TangentSpace I b'` both being definitionally the model space `E`.
`continuous_complexFrame_comp` and its callers, which read frames along `u ∘ g` as frames along
`f`, depend on this definitional equality in the same way. -/
theorem apply_I_smul_of_eq (J : ContMDiffAlmostComplexStructure I n M) {b b' : M} (hb : b' = b)
    {χ : G ≃L[ℝ] TangentSpace I b} (hχ : ∀ v, χ (Complex.I • v) = J b (χ v)) (v : G) :
    (χ : G ≃L[ℝ] TangentSpace I b') (Complex.I • v) = J b' (χ v) := by
  subst hb
  exact hχ v

/-- A continuous family of real frames `χ` along a map `u`, complex linear for `J`, read along a
map `f = u ∘ g` with `g` continuous, is a continuous family of complex frames of `(TM, J)` along
`f`. -/
theorem continuous_complexFrame_comp (J : ContMDiffAlmostComplexStructure I n M)
    [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)] {Z : Type*} [TopologicalSpace Z]
    {u : Z → M} {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
    (hχ : Continuous fun q : Z × G ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχJ : ∀ z v, χ z (Complex.I • v) = J (u z) (χ z v)) {g : Y → Z} (hg : Continuous g)
    (hf : ∀ y, f y = u (g y)) :
    Continuous fun q : Y × G ↦ TotalSpace.mk' G (f q.1)
      (J.complexFrame (b := f q.1) (χ (g q.1)) (J.apply_I_smul_of_eq (hf q.1) (hχJ (g q.1)))
        q.2) :=
  J.continuous_complexFrame (f := f) (χ := fun y ↦ (χ (g y) : G ≃L[ℝ] TangentSpace I (f y)))
    ((hχ.comp ((hg.comp continuous_fst).prodMk continuous_snd)).congr fun q ↦
      TotalSpace.ext (hf q.1).symm HEq.rfl)
    fun y ↦ J.apply_I_smul_of_eq (hf y) (hχJ (g y))

open Module in
/-- **Complex frames along maps from contractible spaces.** For an almost complex structure `J`
on `M` and a complex normed space `G` of half the real dimension of `M`, along a continuous map
`f` from a contractible paracompact R₁ space there are real-linear isomorphisms
`φ y : G ≃ T_(f y) M`, continuous into the tangent bundle, carrying multiplication by `i` to `J`:
frames of the complex vector bundle `(TM, J)` along `f`. -/
theorem exists_continuous_frame (J : ContMDiffAlmostComplexStructure I n M)
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] [R1Space Y] [ParacompactSpace Y] [ContractibleSpace Y]
    (hf : Continuous f) :
    ∃ φ : ∀ y, G ≃L[ℝ] TangentSpace I (f y),
      Continuous (fun q : Y × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      ∀ y v, φ y (Complex.I • v) = J (f y) (φ y v) := by
  have : CompleteSpace G := FiniteDimensional.completeSpace ℂ G
  -- A frame of the complex vector bundle `(TM, J)` along `f`, read as real frames of `TM`.
  set Jc := J.toContinuousComplexStructure
  obtain ⟨ψ, hψ⟩ := _root_.TauCeti.exists_continuous_frame (𝕜 := ℂ) (F := G) (E := Jc.Fiber) hf
  let φ : ∀ y, G ≃L[ℝ] TangentSpace I (f y) := fun y ↦
    ((ψ y).restrictScalars' ℝ).trans (Jc.fiberEquiv (f y))
  have hφ (y : Y) (v : G) : φ y v = Jc.fiberEquiv (f y) (ψ y v) := by
    simp only [φ, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.coe_restrictScalars']
  refine ⟨φ, ((Jc.totalSpaceHomeomorph G).continuous.comp hψ).congr fun q ↦ ?_, fun y v ↦ ?_⟩
  · simp only [Function.comp_apply, Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_apply,
      hφ]
  · rw [hφ, hφ, map_smul, Bundle.ContinuousComplexStructure.fiberEquiv_I_smul]
    exact J.toContinuousComplexStructure_apply (f y) _

end Frame

end TauCeti.ContMDiffAlmostComplexStructure

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {Y : Type*}
  [TopologicalSpace Y] {f : Y → M}

/-- **The change between complex frames for a family of complex structures.** Two continuous
frames of the tangent bundle along a map `f`, with a complex model `G` and both complex linear for
the same maps `K y` of the tangent spaces, which may depend on `y` and not only on the point `f y`,
differ by a continuous family `k` of complex automorphisms of `G`, `φ y = φ' y ∘ k y`. -/
theorem exists_continuous_complex_frame_change_of_intertwine
    {K : ∀ y, TangentSpace I (f y) → TangentSpace I (f y)}
    {φ φ' : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hφ : Continuous fun q : Y × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M))
    (hφ' : Continuous fun q : Y × G ↦ (⟨f q.1, φ' q.1 q.2⟩ : TangentBundle I M))
    (hφK : ∀ y v, φ y (Complex.I • v) = K y (φ y v))
    (hφK' : ∀ y v, φ' y (Complex.I • v) = K y (φ' y v)) :
    ∃ k : Y → G ≃L[ℂ] G, Continuous (fun y ↦ (k y : G →L[ℂ] G)) ∧
      ∀ y v, φ y v = φ' y (k y v) := by
  let k : Y → G ≃L[ℂ] G := fun y ↦
    ((φ y).trans (φ' y).symm).complexOfMapISmul (trans_symm_apply_map_of_intertwine rfl
      (K := fun _ ↦ K y) (hφK y) (hφK' y))
  have hk_apply (y : Y) (v : G) : k y v = (φ' y).symm (φ y v) :=
    ContinuousLinearEquiv.complexOfMapISmul_apply _ _ v
  refine ⟨k, (ContinuousLinearMap.restrictScalarsIsometry ℂ G G ℝ ℝ).isometry.isUniformInducing
    |>.isInducing.continuous_iff.2 ((continuous_trans_symm_of_continuous_frame hφ hφ').congr
      fun y ↦ ContinuousLinearMap.ext fun v ↦ (hk_apply y v).symm), fun y v ↦ ?_⟩
  rw [hk_apply, ContinuousLinearEquiv.apply_symm_apply]

namespace SmoothAlmostComplexStructure

omit [FiniteDimensional ℝ E] in
/-- A smooth almost complex structure, viewed at any regularity as a continuous complex structure on
the tangent bundle, is `J` at every point. -/
@[simp]
theorem toContMDiff_toContinuousComplexStructure_apply (J : SmoothAlmostComplexStructure I M)
    (n : ℕ∞) (x : M) : (J.toContMDiff n).toContinuousComplexStructure x = J.toEndomorphism x :=
  ContinuousLinearMap.ext fun v ↦
    (ContMDiffAlmostComplexStructure.toContinuousComplexStructure_apply _ x v).trans
      (toContMDiff_apply J n x v)

omit [FiniteDimensional ℝ E] in
/-- A real frame of `T_b M` complex linear for a smooth almost complex structure `J`, read as a
frame of `T_b' M` at a point `b'` equal to `b`, is complex linear for `J` there. This is
`TauCeti.ContMDiffAlmostComplexStructure.apply_I_smul_of_eq` for a smooth structure, and relies in
the same way on both tangent spaces being definitionally the model space `E`. -/
theorem apply_I_smul_of_eq (J : SmoothAlmostComplexStructure I M) {b b' : M} (hb : b' = b)
    {χ : G ≃L[ℝ] TangentSpace I b} (hχ : ∀ v, χ (Complex.I • v) = J b (χ v)) (v : G) :
    (χ : G ≃L[ℝ] TangentSpace I b') (Complex.I • v) = J b' (χ v) := by
  subst hb
  exact hχ v

/-- **The change between complex frames.** Two continuous frames of the tangent bundle along a map
`f`, with a complex model `G` and both complex linear for an almost complex structure `J`, differ by
a continuous family `k` of complex automorphisms of `G`, `φ y = φ' y ∘ k y`. -/
theorem exists_continuous_complex_frame_change (J : SmoothAlmostComplexStructure I M)
    {φ φ' : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hφ : Continuous fun q : Y × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M))
    (hφ' : Continuous fun q : Y × G ↦ (⟨f q.1, φ' q.1 q.2⟩ : TangentBundle I M))
    (hφJ : ∀ y v, φ y (Complex.I • v) = J (f y) (φ y v))
    (hφJ' : ∀ y v, φ' y (Complex.I • v) = J (f y) (φ' y v)) :
    ∃ k : Y → G ≃L[ℂ] G, Continuous (fun y ↦ (k y : G →L[ℂ] G)) ∧
      ∀ y v, φ y v = φ' y (k y v) :=
  exists_continuous_complex_frame_change_of_intertwine (K := fun y ↦ J (f y)) hφ hφ' hφJ hφJ'

end SmoothAlmostComplexStructure

end TauCeti

namespace TauCeti

section Pullback

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {Y : Type*} [TopologicalSpace Y]

/-- **Complex structures along a map as a complex structure on the pullback.** Complex structures
`K y` on the tangent spaces along a continuous map `g`, forming a continuous map into the
endomorphism bundle, as a continuous complex structure on the pullback bundle `g^* TM`. -/
def pullbackContinuousComplexStructure (g : C(Y, M))
    (K : ∀ y, AlmostComplexStructure (TangentSpace I (g y)))
    (hK : Continuous fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (g y)
        (K y).toLinearMap.toContinuousLinearMap) :
    Bundle.ContinuousComplexStructure E ((g : Y → M) *ᵖ (TangentSpace I)) where
  toFun y := (K y).toLinearMap.toContinuousLinearMap
  comp_self y := ContinuousLinearMap.ext fun v ↦ (K y).apply_apply v
  continuous := (Bundle.Pullback.continuous_hom_section_iff g _).2 hK

/-- The complex structure `TauCeti.pullbackContinuousComplexStructure g K hK` is `K y` at `y`. -/
@[simp]
theorem pullbackContinuousComplexStructure_apply (g : C(Y, M))
    (K : ∀ y, AlmostComplexStructure (TangentSpace I (g y)))
    (hK : Continuous fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (g y)
        (K y).toLinearMap.toContinuousLinearMap) (y : Y)
    (v : ((g : Y → M) *ᵖ (TangentSpace I)) y) :
    pullbackContinuousComplexStructure g K hK y v = K y v :=
  (rfl)

open Module in
/-- **Frames along a map from frames of the pullback.** Let `K y` be complex structures on the
tangent spaces along a continuous map `g`, forming a continuous map into the endomorphism bundle,
and let `G` be a complex normed space of half the real dimension of `M`. A continuous frame `φ` of
the complex vector bundle `(g^* TM, K)` gives a frame `χ` of the tangent spaces along `g`,
continuous into the tangent bundle and complex linear for `K`, which is `φ` read in `TM`. -/
theorem exists_continuous_frame_of_pullbackContinuousComplexStructure {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] {g : C(Y, M)}
    {K : ∀ y, AlmostComplexStructure (TangentSpace I (g y))}
    {hK : Continuous fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (g y)
        (K y).toLinearMap.toContinuousLinearMap}
    {φ : ∀ y, G ≃L[ℂ] (pullbackContinuousComplexStructure g K hK).Fiber y}
    (hφ : Continuous fun q : Y × G ↦ TotalSpace.mk' G q.1 (φ q.1 q.2)) :
    ∃ χ : ∀ y, G ≃L[ℝ] TangentSpace I (g y),
      Continuous (fun q : Y × G ↦ (⟨g q.1, χ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ y v, χ y (Complex.I • v) = K y (χ y v)) ∧
      ∀ y v, χ y v = (pullbackContinuousComplexStructure g K hK).fiberEquiv y (φ y v) := by
  let χ (y : Y) : G ≃L[ℝ] TangentSpace I (g y) :=
    ((φ y).restrictScalars' ℝ).trans ((pullbackContinuousComplexStructure g K hK).fiberEquiv y)
  have hχ (y : Y) (v : G) :
      χ y v = (pullbackContinuousComplexStructure g K hK).fiberEquiv y (φ y v) := by
    refine (ContinuousLinearEquiv.trans_apply _ _ _).trans ?_
    exact congrArg _ (congrFun (ContinuousLinearEquiv.coe_restrictScalars' ℝ (φ y)) v)
  refine ⟨χ, ((Pullback.continuous_lift E (TangentSpace I) (g : Y → M)).comp
    ((pullbackContinuousComplexStructure g K hK).continuous_totalSpaceMk_fiberEquiv G
      (g := Prod.fst) hφ)).congr fun q ↦ ?_, fun y v ↦ ?_, hχ⟩
  · rw [Function.comp_apply, hχ]
    exact Pullback.lift_mk _ _ _
  · rw [hχ, hχ, map_smul, Bundle.ContinuousComplexStructure.fiberEquiv_I_smul,
      pullbackContinuousComplexStructure_apply]

end Pullback

end TauCeti
