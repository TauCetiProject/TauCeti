/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Restricting tangent fields to open submanifolds

The canonical tangent-space identifications of open submanifolds preserve regularity, at every
order. At every point, the tangent-bundle trivialization of an open submanifold reads tangent
vectors as the ambient one does
(`TauCeti.Manifold.trivializationAt_tangentSpace_opens_eq`). So a map into the tangent
bundle of an open submanifold is `C^n` exactly when it is as a map into the ambient tangent
bundle, even within a set (`TauCeti.Manifold.contMDiffWithinAt_tangentBundle_opens_iff`).
This also holds at a point (`TauCeti.Manifold.contMDiffAt_tangentBundle_opens_iff`), for native Hom
sections restricted to open products and for restricted vector fields
(`TauCeti.Manifold.contMDiffAt_restrictOpen_vectorField`,
`TauCeti.Manifold.contMDiff_restrictOpen_vectorField`).
The time-dependent version
(`ContMDiffOn.contMDiffOn_timeDependentField_opens`) only needs joint regularity over the open
submanifold and the chosen times. Conversely, joint regularity can be checked on open submanifolds
(`TauCeti.contMDiffAt_timeDependentField_of_opens`). Likewise a field of linear maps between
tangent spaces along two maps, regular on the tangent bundle pulled back along the first, stays
regular when both maps are read as maps into open submanifolds
(`TauCeti.Manifold.contMDiff_pullback_codRestrict`) or restricted to an open subset of their source
(`TauCeti.Manifold.contMDiff_pullback_comp_subtypeVal`), and its tangent coordinates along the
restricted maps are those along the original maps
(`TauCeti.Manifold.inTangentCoordinates_eq_inCoordinates_of_comp_subtypeVal`). The coordinate
comparison uses the inherited tangent charts and applies to arbitrary normed models, without
completeness or finite-dimensionality assumptions.

The differential of the restriction of a map to open subsets, as a point of the ambient tangent
bundle, is the differential of the map
(`TauCeti.Manifold.totalSpaceMk_mfderiv_of_subtype_val_comp_eq`).
-/

public noncomputable section

open Bundle FiberBundle TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti.Manifold
variable {𝕜 E H M F H' N : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' 1 N]

section RestrictOpenSection

/-! ### Sections of the tangent bundle over open submanifolds -/

/-- A map into the tangent bundle of an open submanifold is `C^n` within a set exactly when
its ambient representative is. The tangent spaces and their local trivializations coincide. -/
theorem contMDiffWithinAt_tangentBundle_opens_iff {G N' : Type*} [TopologicalSpace G]
    {J : ModelWithCorners 𝕜 F G} [TopologicalSpace N'] [ChartedSpace G N'] {n : ℕ∞ω}
    {U : Opens M} {g : N' → U} {V : N' → E} {s : Set N'} {q : N'} :
    ContMDiffWithinAt J I.tangent n (fun q ↦ (⟨g q, V q⟩ : TangentBundle I U)) s q ↔
      ContMDiffWithinAt J I.tangent n (fun q ↦ (⟨(g q : M), V q⟩ : TangentBundle I M)) s q := by
  rw [contMDiffWithinAt_totalSpace_iff, contMDiffWithinAt_totalSpace_iff]
  simp only
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff U g s q]
  refine and_congr_right fun _ ↦ ?_
  exact iff_of_eq (congrArg (fun f ↦ ContMDiffWithinAt J 𝓘(𝕜, E) n f s q)
    (funext fun y ↦ trivializationAt_tangentSpace_opens_eq (I := I) (g q) (g y) (V y)))

/-- Reading a map into the tangent bundle of an open submanifold in the ambient bundle
preserves and reflects pointwise regularity. -/
theorem contMDiffAt_tangentBundle_opens_iff {G N' : Type*} [TopologicalSpace G]
    {J : ModelWithCorners 𝕜 F G} [TopologicalSpace N'] [ChartedSpace G N'] {n : ℕ∞ω}
    {U : Opens M} {g : N' → U} {V : N' → E} {q : N'} :
    ContMDiffAt J I.tangent n (fun q ↦ (⟨g q, V q⟩ : TangentBundle I U)) q ↔
      ContMDiffAt J I.tangent n (fun q ↦ (⟨(g q : M), V q⟩ : TangentBundle I M)) q :=
  contMDiffWithinAt_tangentBundle_opens_iff (s := Set.univ)

/-- A field of linear maps `C q : T_(i q) M → T_(j q) N`, `C^n` on the tangent bundle pulled back
along `i`, stays `C^n` when `i` and `j` are read as maps `i'` and `j'` into open submanifolds `W`
and `W'`. -/
theorem contMDiff_pullback_codRestrict {EQ HQ Q K K' : Type*} [NormedAddCommGroup EQ]
    [NormedSpace 𝕜 EQ] [TopologicalSpace HQ] {J : ModelWithCorners 𝕜 EQ HQ} [TopologicalSpace Q]
    [ChartedSpace HQ Q] {n : ℕ∞ω} {W : Opens M} {W' : Opens N}
    [FunLike K Q M] [ContinuousMapClass K Q M] [FunLike K' Q W] [ContinuousMapClass K' Q W]
    {i : K} (hi : ContMDiff J I n i) {i' : K'} (hi' : ContMDiff J I n i')
    (hii' : Subtype.val ∘ i' = i) {j : Q → N} {j' : Q → W'} (hjj' : Subtype.val ∘ j' = j)
    {C : ∀ q, TangentSpace I (i q) →L[𝕜] TangentSpace I' (j q)}
    (hC : ContMDiff (J.prod 𝓘(𝕜, E)) (I'.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle I' N))) :
    ContMDiff (J.prod 𝓘(𝕜, E)) (I'.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace E ((i' : Q → W) *ᵖ (TangentSpace I)) ↦
        (⟨j' p.proj, C p.proj p.snd⟩ : TangentBundle I' W')) := by
  -- The identity of the common fibres, from the bundle pulled back along `i'` to that along `i`.
  have hid : ContMDiff (J.prod 𝓘(𝕜, E)) (J.prod 𝓘(𝕜, E)) n
      (fun p : TotalSpace E ((i' : Q → W) *ᵖ (TangentSpace I)) ↦
        (⟨p.proj, p.snd⟩ : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)))) := by
    refine (Bundle.Pullback.contMDiff_iff i hi).2 ⟨contMDiff_proj _, fun p ↦ ?_⟩
    have h := contMDiffAt_tangentBundle_opens_iff.1
      (Bundle.Pullback.contMDiff_lift (F := E) (E := TangentSpace I) i' hi' p)
    have he : (fun p : TotalSpace E ((i' : Q → W) *ᵖ (TangentSpace I)) ↦
        (⟨(i' p.proj : M), p.snd⟩ : TangentBundle I M)) =
        fun p ↦ (⟨i p.proj, p.snd⟩ : TangentBundle I M) := funext fun p ↦ by
      rw [← congrFun hii' p.proj, Function.comp_apply]
    rw [he] at h
    exact h
  have he : (fun p : TotalSpace E ((i' : Q → W) *ᵖ (TangentSpace I)) ↦
      (⟨(j' p.proj : N), C p.proj p.snd⟩ : TangentBundle I' N)) =
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle I' N)) ∘
        fun p ↦ (⟨p.proj, p.snd⟩ : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I))) :=
    funext fun p ↦ by rw [Function.comp_apply, ← congrFun hjj' p.proj, Function.comp_apply]
  intro p
  refine contMDiffAt_tangentBundle_opens_iff.2 ?_
  rw [he]
  exact (hC.comp hid) p

/-- A field of linear maps `C q : T_(i q) M → T_(j q) N`, `C^n` on the tangent bundle pulled back
along `i`, stays `C^n` when `i` and `j` are restricted to an open subset `U` of their source. -/
theorem contMDiff_pullback_comp_subtypeVal {EQ HQ Q K K' : Type*} [NormedAddCommGroup EQ]
    [NormedSpace 𝕜 EQ] [TopologicalSpace HQ] {J : ModelWithCorners 𝕜 EQ HQ} [TopologicalSpace Q]
    [ChartedSpace HQ Q] {n : ℕ∞ω} {U : Opens Q}
    [FunLike K Q M] [ContinuousMapClass K Q M] [FunLike K' U M] [ContinuousMapClass K' U M]
    {i : K} (hi : ContMDiff J I n i) {i' : K'} (hi' : ContMDiff J I n i')
    (hii' : ⇑i' = i ∘ Subtype.val) {j : Q → N} {j' : U → N} (hjj' : j' = j ∘ Subtype.val)
    {C : ∀ q, TangentSpace I (i q) →L[𝕜] TangentSpace I' (j q)}
    (hC : ContMDiff (J.prod 𝓘(𝕜, E)) (I'.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle I' N))) :
    ContMDiff (J.prod 𝓘(𝕜, E)) (I'.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace E ((i' : U → M) *ᵖ (TangentSpace I)) ↦
        (⟨j' p.proj, C p.proj p.snd⟩ : TangentBundle I' N)) := by
  -- The identity of the common fibres, from the bundle pulled back along `i'` to that along `i`.
  have hid : ContMDiff (J.prod 𝓘(𝕜, E)) (J.prod 𝓘(𝕜, E)) n
      (fun p : TotalSpace E ((i' : U → M) *ᵖ (TangentSpace I)) ↦
        (⟨p.proj, p.snd⟩ : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)))) := by
    refine (Bundle.Pullback.contMDiff_iff i hi).2
      ⟨contMDiff_subtypeVal.comp (contMDiff_proj _), ?_⟩
    have he : (fun p : TotalSpace E ((i' : U → M) *ᵖ (TangentSpace I)) ↦
        (⟨i' p.proj, p.snd⟩ : TangentBundle I M)) =
        fun p ↦ (⟨i p.proj, p.snd⟩ : TangentBundle I M) := funext fun p ↦ by
      rw [hii', Function.comp_apply]
    have h := Bundle.Pullback.contMDiff_lift (F := E) (E := TangentSpace I) i' hi'
    exact he ▸ h
  have he : (fun p : TotalSpace E ((i' : U → M) *ᵖ (TangentSpace I)) ↦
      (⟨j' p.proj, C p.proj p.snd⟩ : TangentBundle I' N)) =
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle I' N)) ∘
        fun p ↦ (⟨p.proj, p.snd⟩ : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I))) :=
    funext fun p ↦ by rw [Function.comp_apply, hjj', Function.comp_apply]
  rw [he]
  exact hC.comp hid

/-- Tangent coordinates of a field of linear maps along the restrictions `f'` and `g'` of two maps
`f` and `g` to an open subset `U` of their source are its coordinates along `f` and `g`. -/
theorem inTangentCoordinates_eq_inCoordinates_of_comp_subtypeVal {Q : Type*}
    [TopologicalSpace Q] {U : Opens Q} {f : Q → M} {g : Q → N} {f' : U → M} {g' : U → N}
    (hf : f' = f ∘ Subtype.val) (hg : g' = g ∘ Subtype.val)
    (A : ∀ q : U, TangentSpace I (f' q) →L[𝕜] TangentSpace I' (g' q)) (q x : U) :
    inTangentCoordinates I I' f' g' A q x =
      ContinuousLinearMap.inCoordinates E (TangentSpace I) F (TangentSpace I') (f q) (f x) (g q)
        (g x) (A x) := by
  subst hf hg
  rfl

end RestrictOpenSection

omit [IsManifold I 1 M] [IsManifold I' 1 N] in
/-- If a map `Ψ` between open subsets `U` and `U'` is the restriction of a map `Φ : M → N`,
then its differential `dΨ_x v`, as a point of the tangent bundle of `N`, is `dΦ_x v`: the base
points `Ψ x` and `Φ x` agree, and so do the differentials on the common model space. -/
theorem totalSpaceMk_mfderiv_of_subtype_val_comp_eq {U : Opens M} {U' : Opens N} {Φ : M → N}
    {Ψ : U → U'} (hΨ : Subtype.val ∘ Ψ = Φ ∘ Subtype.val) (x : U) (v : TangentSpace I x) :
    (⟨(Ψ x : N), mfderiv I I' Ψ x v⟩ : TotalSpace F (TangentSpace I' : N → Type _)) =
      ⟨Φ x, mfderiv I I' Φ x v⟩ := by
  rw [mfderiv_apply_of_subtype_val_comp_eq hΨ v]
  -- The base points `Ψ x` and `Φ x` agree by `hΨ`.
  generalize hy : ((Ψ x : U') : N) = y
  obtain rfl : y = Φ x := hy.symm.trans (congrFun hΨ x)
  rfl

/-- Read a tangent Hom field restricted to open submanifolds in the inherited coordinates. The
coordinates agree at every pair of points, whether or not they lie in the base sets. -/
theorem inCoordinates_openTangentSpaceHom_eq {U : Opens M} {V : Opens N} {x y : U} {x' y' : V}
    (A : TangentSpace I (y : M) →L[𝕜] TangentSpace I' (y' : N)) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I : U → Type _) F
      (TangentSpace I' : V → Type _) x y x' y'
      ((tangentSpaceOpenEquiv (I := I') y').symm.toContinuousLinearMap.comp
        (A.comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap)) =
    ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _) F
      (TangentSpace I' : N → Type _) (x : M) (y : M) (x' : N) (y' : N) A := by
  ext v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  rw [tangentSpaceOpenEquiv_symmL_trivializationAt,
    continuousLinearMapAt_trivializationAt_tangentSpaceOpenEquiv_symm]

/-- Restrict a tangent Hom field on a product to open submanifolds in both factors. -/
def restrictOpenTangentSpaceHom
    (A : ∀ q : M × N, TangentSpace I q.1 →L[𝕜] TangentSpace I' q.2)
    (U : Opens M) (V : Opens N) (q : U × V) :
    TangentSpace I q.1 →L[𝕜] TangentSpace I' q.2 :=
  (tangentSpaceOpenEquiv (I := I') q.2).symm.toContinuousLinearMap.comp
    ((A (q.1, q.2)).comp (tangentSpaceOpenEquiv (I := I) q.1).toContinuousLinearMap)

omit [IsManifold I 1 M] [IsManifold I' 1 N] in
@[simp]
theorem restrictOpenTangentSpaceHom_apply
    (A : ∀ q : M × N, TangentSpace I q.1 →L[𝕜] TangentSpace I' q.2)
    (U : Opens M) (V : Opens N) (q : U × V) (v : TangentSpace I q.1) :
    restrictOpenTangentSpaceHom A U V q v = (tangentSpaceOpenEquiv (I := I') q.2).symm
      (A (q.1, q.2) (tangentSpaceOpenEquiv (I := I) q.1 v)) := (rfl)

/-- Restricting a native tangent Hom section to open products preserves its exact regularity. -/
theorem contMDiff_restrictOpenTangentSpaceHom {n : ℕ∞ω}
    (A : ∀ q : M × N, TangentSpace I q.1 →L[𝕜] TangentSpace I' q.2)
    (U : Opens M) (V : Opens N)
    (hA : ContMDiff (I.prod I') ((I.prod I').prod 𝓘(𝕜, E →L[𝕜] F)) n
      (fun q : M × N ↦ TotalSpace.mk' (E →L[𝕜] F)
        (E := fun q : M × N ↦
          (((ContMDiffMap.fst : C^∞⟮I.prod I', M × N; I, M⟯) : M × N → M) *ᵖ
            (TangentSpace I)) q →L[𝕜]
          (((ContMDiffMap.snd : C^∞⟮I.prod I', M × N; I', N⟯) : M × N → N) *ᵖ
            (TangentSpace I')) q) q (A q))) :
    ContMDiff (I.prod I') ((I.prod I').prod 𝓘(𝕜, E →L[𝕜] F)) n
      (fun q : U × V ↦ TotalSpace.mk' (E →L[𝕜] F)
        (E := fun q : U × V ↦
          (((ContMDiffMap.fst : C^∞⟮I.prod I', U × V; I, U⟯) : U × V → U) *ᵖ
            (TangentSpace I)) q →L[𝕜]
          (((ContMDiffMap.snd : C^∞⟮I.prod I', U × V; I', V⟯) : U × V → V) *ᵖ
            (TangentSpace I')) q) q (restrictOpenTangentSpaceHom A U V q)) := by
  have hinc : ContMDiff (I.prod I') (I.prod I') n
      (fun q : U × V ↦ ((q.1 : M), (q.2 : N))) :=
    ((contMDiff_subtypeVal (I := I) (U := U)).comp contMDiff_fst).prodMk
      ((contMDiff_subtypeVal (I := I') (U := V)).comp contMDiff_snd)
  intro q
  have ha := (contMDiffAt_hom_bundle _).mp ((hA.comp hinc) q)
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ha.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [(continuousAt_subtypeVal.comp continuousAt_fst).eventually
      ((trivializationAt E (TangentSpace I : M → Type _) (q.1 : M)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (q.1 : M))),
    (continuousAt_subtypeVal.comp continuousAt_snd).eventually
      ((trivializationAt F (TangentSpace I' : N → Type _) (q.2 : N)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt F (TangentSpace I' : N → Type _) (q.2 : N))),
    continuousAt_fst.eventually
      ((trivializationAt E (TangentSpace I : U → Type _) q.1).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) q.1)),
    continuousAt_snd.eventually
      ((trivializationAt F (TangentSpace I' : V → Type _) q.2).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt F (TangentSpace I' : V → Type _) q.2))]
      with y hyM hyN hyU hyV
  -- `erw` identifies each pulled-back tangent fibre with the original model instance.
  erw [ContinuousLinearMap.inCoordinates_pullback_of_mem
    (ContMDiffMap.fst : C^∞⟮I.prod I', M × N; I, M⟯)
    (ContMDiffMap.snd : C^∞⟮I.prod I', M × N; I', N⟯) _ _ _ hyM hyN,
    ContinuousLinearMap.inCoordinates_pullback_of_mem
      (ContMDiffMap.fst : C^∞⟮I.prod I', U × V; I, U⟯)
      (ContMDiffMap.snd : C^∞⟮I.prod I', U × V; I', V⟯) _ _ _ hyU hyV]
  exact inCoordinates_openTangentSpaceHom_eq (A (y.1, y.2))

section Endomorphism

variable {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace 𝕜 ES]
  [TopologicalSpace HS] {IS : ModelWithCorners 𝕜 ES HS}
  [TopologicalSpace S] [ChartedSpace HS S]

/-- Restrict a parameter-dependent tangent endomorphism to an open target submanifold. -/
def restrictOpenTangentSpaceEnd
    (A : ∀ q : S × M, TangentSpace I q.2 →L[𝕜] TangentSpace I q.2)
    (U : Opens M) (q : S × U) : TangentSpace I q.2 →L[𝕜] TangentSpace I q.2 :=
  (tangentSpaceOpenEquiv (I := I) q.2).symm.toContinuousLinearMap.comp
    ((A (q.1, q.2)).comp (tangentSpaceOpenEquiv (I := I) q.2).toContinuousLinearMap)

omit [IsManifold I 1 M] [IsManifold I' 1 N] [TopologicalSpace S] in
@[simp]
theorem restrictOpenTangentSpaceEnd_apply
    (A : ∀ q : S × M, TangentSpace I q.2 →L[𝕜] TangentSpace I q.2)
    (U : Opens M) (q : S × U) (v : TangentSpace I q.2) :
    restrictOpenTangentSpaceEnd A U q v = (tangentSpaceOpenEquiv (I := I) q.2).symm
      (A (q.1, q.2) (tangentSpaceOpenEquiv (I := I) q.2 v)) := (rfl)

/-- Open restriction preserves the joint finite regularity of a parameter-dependent tangent
endomorphism field, including continuous fields. -/
theorem contMDiff_restrictOpenTangentSpaceEnd {n : ℕ∞ω}
    (A : ∀ q : S × M, TangentSpace I q.2 →L[𝕜] TangentSpace I q.2) (U : Opens M)
    (hA : ContMDiff (IS.prod I) (I.prod 𝓘(𝕜, E →L[𝕜] E)) n
      (fun q : S × M ↦ TotalSpace.mk' (E →L[𝕜] E)
        (E := fun x : M ↦ TangentSpace I x →L[𝕜] TangentSpace I x) q.2 (A q))) :
    ContMDiff (IS.prod I) (I.prod 𝓘(𝕜, E →L[𝕜] E)) n
      (fun q : S × U ↦ TotalSpace.mk' (E →L[𝕜] E)
        (E := fun x : U ↦ TangentSpace I x →L[𝕜] TangentSpace I x) q.2
        (restrictOpenTangentSpaceEnd A U q)) := by
  have hinc : ContMDiff (IS.prod I) (IS.prod I) n
      (fun q : S × U ↦ (q.1, (q.2 : M))) :=
    contMDiff_fst.prodMk ((contMDiff_subtypeVal (I := I) (U := U)).comp contMDiff_snd)
  intro q
  have ha := (contMDiffAt_hom_bundle _).mp ((hA.comp hinc) q)
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_snd, ha.2.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)⟩
  exact inCoordinates_openTangentSpaceHom_eq (A (y.1, y.2))

end Endomorphism

section VectorField

/-- Restricting a vector field to an open submanifold, through the canonical tangent-space
identification, preserves `C^n` regularity at a point. -/
theorem contMDiffAt_restrictOpen_vectorField {n : ℕ∞ω} {X : Π x : M, TangentSpace I x}
    {U : Opens M} {x : U} (hX : ContMDiffAt I I.tangent n (T% X) (x : M)) :
    ContMDiffAt I I.tangent n
      (T% fun y : U ↦ (tangentSpaceOpenEquiv (I := I) y).symm (X y)) x := by
  rw [contMDiffAt_section_iff]
  refine (contMDiffAt_subtype_iff.2 ((contMDiffAt_section_iff (x : M)).1 hX)).congr_of_eventuallyEq
    ?_
  refine .of_forall fun y ↦ ?_
  dsimp only
  rw [tangentSpaceOpenEquiv_symm_apply]
  -- `X y` is read in the model space `E`, which each tangent space is by definition.
  exact trivializationAt_tangentSpace_opens_eq (E := E) x y (X y)

/-- Restricting a `C^n` vector field to an open submanifold, through the canonical tangent-space
identification, gives a `C^n` vector field. -/
theorem contMDiff_restrictOpen_vectorField {n : ℕ∞ω} {X : Π x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent n (T% X)) (U : Opens M) :
    ContMDiff I I.tangent n (T% fun y : U ↦ (tangentSpaceOpenEquiv (I := I) y).symm (X y)) :=
  fun x ↦ contMDiffAt_restrictOpen_vectorField (hX x)

/-- Restrict a vector field to the tangent bundle of an open submanifold, using the
differential of the inclusion to identify its tangent spaces with the ambient ones. -/
def _root_.TopologicalSpace.Opens.restrictVectorField (U : Opens M) {n : ℕ∞ω} :
    Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[𝕜]
      Cₛ^n⟮I; E, (TangentSpace I : U → Type _)⟯ where
  toFun X := ⟨fun x ↦ (tangentSpaceOpenEquiv (I := I) x).symm (X x),
    fun x ↦ contMDiffAt_restrictOpen_vectorField (X.contMDiff (x : M))⟩
  map_add' X Y := ContMDiffSection.ext fun x ↦
    (tangentSpaceOpenEquiv (I := I) x).symm.map_add (X x) (Y x)
  map_smul' a X := ContMDiffSection.ext fun x ↦
    (tangentSpaceOpenEquiv (I := I) x).symm.map_smul a (X x)

/-- The inclusion takes the value of the restricted field to the ambient vector. -/
@[simp]
theorem _root_.TopologicalSpace.Opens.restrictVectorField_apply (U : Opens M) {n : ℕ∞ω}
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) (x : U) :
    U.restrictVectorField X x = (tangentSpaceOpenEquiv (I := I) x).symm (X x) :=
  (rfl)

end VectorField

end TauCeti.Manifold

namespace TauCeti

open Set Filter

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {U : Opens M}
  {F H' P : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 F H'} [TopologicalSpace P] [ChartedSpace H' P]

/-- A time-dependent field jointly `C^n` on `T × U` restricts to a jointly `C^n` field of the
open submanifold `U` for the same parameters. The parameter space `P` can be any charted space,
including an open time interval, and `T` need not be open in `P`. -/
theorem _root_.ContMDiffOn.contMDiffOn_timeDependentField_opens {n : ℕ∞ω} {T : Set P}
    {X : P → (x : M) → TangentSpace I x}
    (hX : ContMDiffOn (J.prod I) I.tangent n
      (fun p : P × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (T ×ˢ (U : Set M))) :
    ContMDiffOn (J.prod I) I.tangent n
      (fun p : P × U ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I U)) (T ×ˢ univ) := fun p hp ↦
  Manifold.contMDiffWithinAt_tangentBundle_opens_iff.2
    (hX.comp (s := T ×ˢ (univ : Set U)) (contMDiff_id.prodMap contMDiff_subtypeVal).contMDiffOn
      (fun q hq ↦ ⟨hq.1, q.2.property⟩) p hp)

/-- **A time-dependent vector field jointly `C^n` on `P × U` restricts to a jointly `C^n` field
on the open submanifold `U`.** -/
theorem _root_.ContMDiffOn.contMDiff_timeDependentField_opens {n : ℕ∞ω}
    {X : P → (x : M) → TangentSpace I x}
    (hX : ContMDiffOn (J.prod I) I.tangent n
      (fun p : P × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (univ ×ˢ (U : Set M))) :
    ContMDiff (J.prod I) I.tangent n
      (fun p : P × U ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I U)) := by
  simpa only [univ_prod_univ, contMDiffOn_univ] using hX.contMDiffOn_timeDependentField_opens

/-- **A parameterized vector field is `C^n` where it agrees with a `C^n` field on an open
submanifold.** Suppose that for every parameter in an open set `T`, the field `X` agrees on `U`
with the image of `Y` under the tangent map of the inclusion `U → M`. If `Y` is jointly `C^n` on
`T × U`, then `X` is jointly `C^n` at every point of `T × U`. -/
theorem contMDiffAt_timeDependentField_of_opens {n : ℕ∞ω} {X : P → (x : M) → TangentSpace I x}
    {Y : P → (x : U) → TangentSpace I x} {T : Set P} (hT : IsOpen T)
    (hY : ContMDiffOn (J.prod I) I.tangent n
      (fun q : P × U ↦ (⟨q.2, Y q.1 q.2⟩ : TangentBundle I U)) (T ×ˢ univ))
    (hXY : ∀ t ∈ T, ∀ x : U, X t x = mfderiv I I (Subtype.val : U → M) x (Y t x))
    {t₀ : P} (ht₀ : t₀ ∈ T) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ContMDiffAt (J.prod I) I.tangent n
      (fun p : P × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (t₀, x₀) := by
  -- On the open set `T × U`, the field `X` is `Y` pushed forward to `M`.
  let W : Opens (P × M) := ⟨T ×ˢ U, hT.prod U.isOpen⟩
  let e : W → P × U := fun q ↦ (q.val.1, ⟨q.val.2, q.property.2⟩)
  have he : ContMDiff (J.prod I) (J.prod I) n e :=
    (contMDiff_fst.comp contMDiff_subtypeVal).prodMk
      ((TauCeti.ContMDiff.subtypeVal_comp_iff U (fun q : W ↦ (⟨q.val.2, q.property.2⟩ : U))).1
        (contMDiff_snd.comp contMDiff_subtypeVal))
  have heq : (fun q : W ↦ (⟨q.val.2, X q.val.1 q.val.2⟩ : TangentBundle I M)) =
      tangentMap I I (Subtype.val : U → M) ∘
        (fun q : P × U ↦ (⟨q.2, Y q.1 q.2⟩ : TangentBundle I U)) ∘ e := by
    funext q
    simp only [Function.comp_apply, tangentMap, e]
    rw [hXY _ q.property.1 ⟨q.val.2, q.property.2⟩]
  refine contMDiffAt_subtype_iff (U := W) (x := ⟨(t₀, x₀), ht₀, hx₀⟩) |>.1 ?_
  rw [heq]
  exact (((contMDiff_subtypeVal (n := ω)).contMDiff_tangentMap le_top).contMDiffAt).comp _
    ((hY.contMDiffAt (x := e ⟨(t₀, x₀), ht₀, hx₀⟩)
      (prod_mem_nhds (hT.mem_nhds ht₀) univ_mem)).comp _ he.contMDiffAt)

end TauCeti
