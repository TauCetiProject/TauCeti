/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Manifold.DeRham.Subcomplex
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Coadjoint
public import TauCeti.Geometry.Manifold.Diffeomorph.Equivariant
public import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.LinearAlgebra.Alternating.Curry

/-!
# Basic forms and basic cohomology of a Lie group action

Let a Lie group `G` act smoothly on a manifold `M`. A differential form on `M` is *basic* when it
is invariant under every element of `G` and vanishes as soon as one of its arguments is tangent to
an orbit (`TauCeti.basicForms`). When `G` acts freely and properly the basic forms are the
pullbacks of the forms on the manifold `M ⧸ G`; when `G` acts locally freely and properly, `M ⧸ G`
is an orbifold and the basic forms on `M` are its differential forms. No such assumption is made
here: the constructions apply to every smooth action.

A form is basic exactly when its pullbacks to `G × M` along the projection and along the action map
agree (`TauCeti.mem_basicForms_iff_mpullback_snd_eq`), and most of the properties below follow
from this description by naturality.

* **The basic complex.** The exterior derivative of a basic form is basic, so the basic real forms
  are a subcomplex `TauCeti.basicSubcomplex` of the de Rham complex. Its cohomology is the *basic
  cohomology* `TauCeti.basicCohomology` of the action.
* **Functoriality.** A smooth map `f : M → N` that is equivariant along a smooth map `ρ : G → G'`
  of Lie groups, `f (g • x) = ρ g • f x`, pulls basic forms back to basic forms
  (`TauCeti.mpullback_mem_basicForms`), hence acts on basic cohomology.
* **Refinements.** If smooth maps `σ : X → M`, `τ : Y → M`, `φ : Y → X` and `b : Y → G` satisfy
  `b y • σ (φ y) = τ y`, then every basic form `α` has `φ^* σ^* α = τ^* α`
  (`TauCeti.SmoothForm.mpullback_mpullback_eq_of_smul_eq`). In particular the pairings
  `⟨ν, d (σ^* A)⟩` of a connection form `A` with a coadjoint-fixed `ν` restrict compatibly
  (`TauCeti.SmoothForm.mpullback_mapCoeff_mextDerivₗ_mpullback_of_smul_eq`).
* **Homotopy invariance.** For a smooth homotopy `Φ : M × [0, 1] → N` through maps equivariant
  along `ρ`, the homotopy operator `θ ↦ h (Φ^* θ)` carries basic forms to basic forms
  (`TauCeti.homotopyOperatorₗ_mpullback_mem_basicForms`), so the ends of `Φ` induce the same map on
  basic cohomology (`TauCeti.basicCohomology.map_eq_of_homotopy`).
* **Transgression.** If an invariant one-form `α` takes a constant value `c(ξ)` on every
  fundamental vector field `ξ_M`, then `dα` is basic, although `α` is not basic unless `c = 0`. The
  class `[dα]` in the basic cohomology depends only on `c`
  (`TauCeti.basicCohomology.transgression_eq`). For a connection form `A` and a
  coadjoint-fixed covector `ν`, taking `α = ⟨ν, A⟩` shows that `⟨ν, dA⟩` is basic
  (`TauCeti.mapCoeff_mextDerivₗ_mem_basicForms_of_connection`); its class
  `TauCeti.basicCohomology.curvaturePairing` is the pairing of the curvature class with `ν`. It is
  the transgression of `⟨ν, A⟩` (`TauCeti.basicCohomology.curvaturePairing_eq_transgression`), so
  it does not depend on `A` (`TauCeti.basicCohomology.curvaturePairing_eq`); it is linear in `ν`
  and natural under equivariant maps (`TauCeti.basicCohomology.map_curvaturePairing`), because an
  equivariant map pulls a connection form back to a connection form
  (`TauCeti.SmoothForm.mpullback_smul_mpullback_eq_mapCoeff_of_map_smul`,
  `TauCeti.SmoothForm.mpullback_apply_fundamentalVectorField_of_map_smul`).

## Main definitions

* `TauCeti.basicForms`: the basic forms of a smooth Lie group action, with values in any normed
  space.
* `TauCeti.basicSubcomplex`, `TauCeti.basicCohomology`: the complex of basic real forms and its
  cohomology.
* `TauCeti.basicCohomology.map`, `TauCeti.basicCohomology.equivOfDiffeomorph`: the maps induced by
  equivariant smooth maps and equivariant diffeomorphisms.
* `TauCeti.basicCohomology.curvaturePairing`: the class `[⟨ν, dA⟩]` of a connection form `A` and
  a coadjoint-fixed covector `ν`.
* `TauCeti.basicCohomology.transgression`: the class `[dα]` of an invariant one-form constant on
  the fundamental vector fields.

## References

* W. Greub, S. Halperin and R. Vanstone, *Connections, Curvature, and Cohomology*, Volume II,
  Academic Press, 1973, Chapters III and VI.
* V. Guillemin and S. Sternberg, *Supersymmetry and Equivariant de Rham Theory*, Springer, 1999,
  Chapter 2.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  (M : Type*) [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Basic forms -/

/-- The **basic forms** of a smooth action of a Lie group `G` on `M`: the smooth forms that are
invariant under every element of `G` and vanish as soon as one of their arguments lies in the orbit
tangent space `𝔤 · x`. -/
def basicForms (k : ℕ) : Submodule ℝ (SmoothForm I' M V k) where
  carrier := {α | (∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α) ∧
    ∀ (x : M) (v : Fin k → TangentSpace I' x) (j : Fin k),
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x → α.val x v = 0}
  add_mem' {α β} hα hβ := ⟨fun g ↦ by rw [map_add, hα.1, hβ.1], fun x v j hj ↦ by
    rw [Submodule.coe_add, Pi.add_apply, add_apply, hα.2 x v j hj,
      hβ.2 x v j hj, add_zero]⟩
  zero_mem' := ⟨fun g ↦ map_zero _, fun _ _ _ _ ↦ rfl⟩
  smul_mem' c α hα := ⟨fun g ↦ by rw [map_smul, hα.1], fun x v j hj ↦ by
    rw [Submodule.coe_smul, Pi.smul_apply, smul_apply, hα.2 x v j hj,
      smul_zero]⟩

variable {I G I' M V}

/-- A form is basic exactly when it is invariant under every element of `G` and vanishes as soon as
one of its arguments is an orbit direction. -/
theorem mem_basicForms {k : ℕ} {α : SmoothForm I' M V k} :
    α ∈ basicForms I G I' M V k ↔
      (∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α) ∧
      ∀ (x : M) (v : Fin k → TangentSpace I' x) (j : Fin k),
        v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x → α.val x v = 0 :=
  Iff.rfl

/-- A form of positive degree is basic exactly when it is invariant and vanishes whenever its first
argument is the value of a fundamental vector field. -/
theorem mem_basicForms_succ {k : ℕ} {α : SmoothForm I' M V (k + 1)} :
    α ∈ basicForms I G I' M V (k + 1) ↔
      (∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α) ∧
      ∀ (x : M) (ξ : GroupLieAlgebra I G) (v : Fin k → TangentSpace I' x),
        α.val x (Matrix.vecCons (fundamentalVectorField I' ξ x) v) = 0 := by
  refine and_congr_right fun _ ↦ ⟨fun h x ξ v ↦ h x _ 0 ?_, fun h x v j hj ↦ ?_⟩
  · rw [Matrix.cons_val_zero, ← InfinitesimalAction.fundamental_apply]
    exact InfinitesimalAction.mem_orbitTangent _ _ ξ
  · obtain ⟨ξ, hξ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ x).1 hj
    rw [InfinitesimalAction.fundamental_apply] at hξ
    exact (α.val x).toAlternatingMap.map_eq_zero_of_curryLeft_eq_zero
      (x := fundamentalVectorField I' ξ x)
      (AlternatingMap.ext fun w ↦ by rw [AlternatingMap.curryLeft_apply_apply]; exact h x ξ w)
      hξ.symm

section Pullback

/-- **Basic forms by pullback to `G × M`.** A form on `M` is basic exactly when its pullbacks
along the projection `G × M → M` and along the action map `(g, x) ↦ g • x` agree. -/
theorem mem_basicForms_iff_mpullback_snd_eq {k : ℕ} {α : SmoothForm I' M V k} :
    α ∈ basicForms I G I' M V k ↔
      SmoothForm.mpullback (Prod.snd : G × M → M) (contMDiff_snd (I := I) (J := I')) α =
        SmoothForm.mpullback (fun q : G × M ↦ q.1 • q.2) ContMDiffSMul.contMDiff_smul α :=
  SmoothForm.mpullback_snd_eq_mpullback_smul_iff.symm

/-- The exterior derivative of a basic form is basic. -/
theorem mextDerivₗ_mem_basicForms {k : ℕ} {α : SmoothForm I' M V k}
    (hα : α ∈ basicForms I G I' M V k) :
    mextDerivₗ I' k α ∈ basicForms I G I' M V (k + 1) := by
  rw [mem_basicForms_iff_mpullback_snd_eq] at hα ⊢
  rw [← SmoothForm.mextDerivₗ_mpullback, ← SmoothForm.mextDerivₗ_mpullback, hα]

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace H₂ G₂] [Group G₂] [LieGroup I₂ ∞ G₂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [MulAction G₂ N]
  [ContMDiffSMul I₂ J ∞ G₂ N]

/-- **Equivariant maps pull basic forms back to basic forms.** Let `f : M → N` be smooth and
equivariant along a smooth map `ρ : G → G₂`, `f (g • x) = ρ g • f x`. Then `f` pulls the basic
forms of `N` back to basic forms of `M`. -/
theorem mpullback_mem_basicForms {ρ : G → G₂} (hρ : ContMDiff I I₂ ∞ ρ) {f : M → N}
    (hf : ContMDiff I' J ∞ f) (hfρ : ∀ (g : G) x, f (g • x) = ρ g • f x) {k : ℕ}
    {α : SmoothForm J N V k} (hα : α ∈ basicForms I₂ G₂ J N V k) :
    SmoothForm.mpullback f hf α ∈ basicForms I G I' M V k := by
  rw [mem_basicForms_iff_mpullback_snd_eq, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback]
  -- `f (g • x) = ρ g • f x`, and `α` does not see the factor `ρ g`.
  exact (SmoothForm.mpullback_smul_eq_mpullback (hρ.comp contMDiff_fst) (hf.comp contMDiff_snd)
    hα.1 hα.2).symm.trans
      (SmoothForm.mpullback_congr _ _ (funext fun q : G × M ↦ (hfρ q.1 q.2).symm) α)

/-- **The homotopy operator of an equivariant homotopy preserves basic forms.** Let
`Φ : M × [0, 1] → N` be a smooth homotopy through maps equivariant along a smooth map `ρ : G → G₂`,
`Φ (g • x, t) = ρ g • Φ (x, t)`. If `θ` is a basic form on `N` with values in a Banach space, then
`h (Φ^* θ)` is a basic form on `M`. -/
theorem homotopyOperatorₗ_mpullback_mem_basicForms [CompleteSpace V] {ρ : G → G₂}
    (hρ : ContMDiff I I₂ ∞ ρ) {Φ : M × Icc (0 : ℝ) 1 → N} (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦρ : ∀ (g : G) x t, Φ (g • x, t) = ρ g • Φ (x, t)) {k : ℕ} {θ : SmoothForm J N V (k + 1)}
    (hθ : θ ∈ basicForms I₂ G₂ J N V (k + 1)) :
    homotopyOperatorₗ (SmoothForm.mpullback Φ hΦ θ) ∈ basicForms I G I' M V k := by
  have hsnd : ContMDiff (I.prod I') I' ∞ (Prod.snd : G × M → M) := contMDiff_snd
  have hact : ContMDiff (I.prod I') I' ∞ fun q : G × M ↦ q.1 • q.2 := ContMDiffSMul.contMDiff_smul
  -- The homotopy operator is natural, so compare the pullbacks of `Φ^* θ` to `(G × M) × [0, 1]`.
  have hnat {a : G × M → M} (ha : ContMDiff (I.prod I') I' ∞ a) :
      SmoothForm.mpullback a ha (homotopyOperatorₗ (SmoothForm.mpullback Φ hΦ θ)) =
        homotopyOperatorₗ (SmoothForm.mpullback (Φ ∘ Prod.map a id)
          (hΦ.comp (ha.prodMap contMDiff_id)) θ) := by
    rw [← SmoothForm.mpullback_mpullback _ _ (ha.prodMap contMDiff_id) hΦ]
    refine Subtype.ext ?_
    rw [SmoothForm.coe_mpullback, homotopyOperatorₗ_apply, homotopyOperatorₗ_apply,
      SmoothForm.coe_mpullback (Prod.map a id)]
    exact (homotopyOperator_mpullback_prodMap_id_of_isSmoothForm (ha.mdifferentiable (by simp))
      ((SmoothForm.mpullback Φ hΦ θ).isSmoothForm.of_le (by simp))).symm
  rw [mem_basicForms_iff_mpullback_snd_eq, hnat hsnd, hnat hact]
  congr 1
  -- `Φ (g • x, t) = ρ g • Φ (x, t)`, and `θ` does not see the factor `ρ g`.
  exact (SmoothForm.mpullback_smul_eq_mpullback
      (γ := fun q : (G × M) × Icc (0 : ℝ) 1 ↦ ρ q.1.1)
      (hρ.comp (contMDiff_fst.comp contMDiff_fst)) (hΦ.comp (hsnd.prodMap contMDiff_id))
      hθ.1 hθ.2).symm.trans
    (SmoothForm.mpullback_congr _ _
      (funext fun q : (G × M) × Icc (0 : ℝ) 1 ↦ (hΦρ q.1.1 q.1.2 q.2).symm) θ)

end Pullback

section Refinement

variable {F K X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X]
  {F' K' Y : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace K']
  {J' : ModelWithCorners ℝ F' K'} [TopologicalSpace Y] [ChartedSpace K' Y] [IsManifold J' ∞ Y]
  {σ : X → M} {τ : Y → M} {φ : Y → X} {b : Y → G}

/-- **Basic forms restrict compatibly to a refinement.** If a form `α` on `M` is basic, then
`φ^* (σ^* α) = τ^* α` for all smooth maps `σ : X → M`, `τ : Y → M`, `φ : Y → X` and `b : Y → G`
with `b y • σ (φ y) = τ y`. -/
theorem SmoothForm.mpullback_mpullback_eq_of_smul_eq {k : ℕ} (hσ : ContMDiff J I' ∞ σ)
    (hτ : ContMDiff J' I' ∞ τ) (hφ : ContMDiff J' J ∞ φ) (hb : ContMDiff J' I ∞ b)
    (h : ∀ y, b y • σ (φ y) = τ y) {α : SmoothForm I' M V k} (hα : α ∈ basicForms I G I' M V k) :
    SmoothForm.mpullback φ hφ (SmoothForm.mpullback σ hσ α) = SmoothForm.mpullback τ hτ α := by
  have hα := mem_basicForms.1 hα
  rw [SmoothForm.mpullback_mpullback, ← SmoothForm.mpullback_smul_eq_mpullback hb (hσ.comp hφ)
    hα.1 hα.2]
  exact SmoothForm.mpullback_congr _ _ (funext h) α

end Refinement

/-! ### The basic complex and basic cohomology -/

variable (I G I' M) in
/-- The complex of basic real forms of a smooth Lie group action, as a subcomplex of the de Rham
complex. -/
def basicSubcomplex : DeRhamSubcomplex I' M where
  forms := basicForms I G I' M ℝ
  mextDerivₗ_mem := mextDerivₗ_mem_basicForms

/-- The forms of the basic subcomplex are the basic forms. -/
@[simp]
theorem basicSubcomplex_forms (k : ℕ) :
    (basicSubcomplex I G I' M).forms k = basicForms I G I' M ℝ k :=
  (rfl)

variable (I G I' M) in
/-- The **basic cohomology** of a smooth action of a Lie group `G` on `M`: closed basic forms
modulo exterior derivatives of basic forms. For a proper and locally free action it is the de Rham
cohomology of the orbifold `M ⧸ G`. -/
abbrev basicCohomology (k : ℕ) : Type _ :=
  (basicSubcomplex I G I' M).cohomology k

namespace basicCohomology

variable (I G) in
/-- The class in basic cohomology of a closed basic form. -/
def mk {k : ℕ} (α : SmoothForm I' M ℝ k) (hα : α ∈ basicForms I G I' M ℝ k)
    (hdα : mextDerivₗ I' k α = 0) : basicCohomology I G I' M k :=
  DeRhamSubcomplex.cohomology.mk (basicSubcomplex I G I' M) k
    ⟨α, DeRhamSubcomplex.mem_closedForms.2 ⟨hα, hdα⟩⟩

/-- The class of a closed basic form in basic cohomology is its class in the cohomology of the basic
subcomplex. -/
theorem mk_def {k : ℕ} (α : SmoothForm I' M ℝ k) (hα : α ∈ basicForms I G I' M ℝ k)
    (hdα : mextDerivₗ I' k α = 0) :
    mk I G α hα hdα = DeRhamSubcomplex.cohomology.mk (basicSubcomplex I G I' M) k
      ⟨α, DeRhamSubcomplex.mem_closedForms.2 ⟨(basicSubcomplex_forms k).ge hα, hdα⟩⟩ :=
  (rfl)

/-- Every basic cohomology class is represented by a closed basic form. -/
theorem exists_mk_eq {k : ℕ} (c : basicCohomology I G I' M k) :
    ∃ α hα hdα, mk I G (I' := I') (M := M) α hα hdα = c := by
  obtain ⟨α, rfl⟩ := DeRhamSubcomplex.cohomology.mk_surjective (basicSubcomplex I G I' M) k c
  obtain ⟨hα, hdα⟩ := DeRhamSubcomplex.mem_closedForms.1 α.property
  exact ⟨α, hα, hdα, rfl⟩

/-- The basic cohomology of an empty manifold vanishes. -/
instance subsingleton_of_isEmpty [IsEmpty M] (k : ℕ) : Subsingleton (basicCohomology I G I' M k) :=
  ⟨fun x y ↦ by
    obtain ⟨α, hα, hdα, rfl⟩ := exists_mk_eq x
    obtain ⟨β, hβ, hdβ, rfl⟩ := exists_mk_eq y
    obtain rfl : α = β := Subtype.ext (funext isEmptyElim)
    rfl⟩

/-- Closed basic forms of positive degree are cohomologous exactly when they differ by the exterior
derivative of a basic form. -/
theorem mk_eq_mk_iff {k : ℕ} {α α' : SmoothForm I' M ℝ (k + 1)}
    {hα : α ∈ basicForms I G I' M ℝ (k + 1)} {hdα : mextDerivₗ I' (k + 1) α = 0}
    {hα' : α' ∈ basicForms I G I' M ℝ (k + 1)} {hdα' : mextDerivₗ I' (k + 1) α' = 0} :
    mk I G α hα hdα = mk I G α' hα' hdα' ↔
      ∃ β ∈ basicForms I G I' M ℝ k, α = α' + mextDerivₗ I' k β := by
  rw [mk, mk, DeRhamSubcomplex.cohomology.mk_eq_mk_iff, DeRhamSubcomplex.exactForms_succ,
    Submodule.mem_map, basicSubcomplex_forms]
  simp only [eq_sub_iff_add_eq', eq_comm (a := α)]

/-- The class of a sum of closed basic forms is the sum of their classes. -/
theorem mk_add {k : ℕ} {α α' : SmoothForm I' M ℝ k} (hα : α ∈ basicForms I G I' M ℝ k)
    (hdα : mextDerivₗ I' k α = 0) (hα' : α' ∈ basicForms I G I' M ℝ k)
    (hdα' : mextDerivₗ I' k α' = 0) :
    mk I G (α + α') (add_mem hα hα') (by rw [map_add, hdα, hdα', add_zero]) =
      mk I G α hα hdα + mk I G α' hα' hdα' :=
  (DeRhamSubcomplex.cohomology.mk (basicSubcomplex I G I' M) k).map_add ⟨α, _⟩ ⟨α', _⟩

/-- The class of a closed basic form is zero exactly when the form is an exact form of the basic
subcomplex: zero in degree zero, and the exterior derivative of a basic form in positive degree. -/
@[simp]
theorem mk_eq_zero_iff {k : ℕ} {α : SmoothForm I' M ℝ k} {hα : α ∈ basicForms I G I' M ℝ k}
    {hdα : mextDerivₗ I' k α = 0} :
    mk I G α hα hdα = 0 ↔ α ∈ (basicSubcomplex I G I' M).exactForms k :=
  DeRhamSubcomplex.cohomology.mk_eq_zero_iff

/-- The class of the zero form is zero. -/
@[simp]
theorem mk_zero {k : ℕ} :
    mk I G (0 : SmoothForm I' M ℝ k) (zero_mem _) (map_zero _) = 0 :=
  (DeRhamSubcomplex.cohomology.mk (basicSubcomplex I G I' M) k).map_zero

/-- The class of a scalar multiple of a closed basic form is the scalar multiple of its class. -/
theorem mk_smul {k : ℕ} (r : ℝ) {α : SmoothForm I' M ℝ k} (hα : α ∈ basicForms I G I' M ℝ k)
    (hdα : mextDerivₗ I' k α = 0) :
    mk I G (r • α) (Submodule.smul_mem _ r hα) (by rw [map_smul, hdα, smul_zero]) =
      r • mk I G α hα hdα :=
  (DeRhamSubcomplex.cohomology.mk (basicSubcomplex I G I' M) k).map_smul r ⟨α, _⟩

/-- The class of the negative of a closed basic form is the negative of its class. -/
theorem mk_neg {k : ℕ} {α : SmoothForm I' M ℝ k} (hα : α ∈ basicForms I G I' M ℝ k)
    (hdα : mextDerivₗ I' k α = 0) :
    mk I G (-α) (neg_mem hα) (by rw [map_neg, hdα, neg_zero]) = -mk I G α hα hdα :=
  map_neg (DeRhamSubcomplex.cohomology.mk (basicSubcomplex I G I' M) k) ⟨α, _⟩

/-- The class of a difference of closed basic forms is the difference of their classes. -/
theorem mk_sub {k : ℕ} {α α' : SmoothForm I' M ℝ k} (hα : α ∈ basicForms I G I' M ℝ k)
    (hdα : mextDerivₗ I' k α = 0) (hα' : α' ∈ basicForms I G I' M ℝ k)
    (hdα' : mextDerivₗ I' k α' = 0) :
    mk I G (α - α') (sub_mem hα hα') (by rw [map_sub, hdα, hdα', sub_zero]) =
      mk I G α hα hdα - mk I G α' hα' hdα' :=
  map_sub (DeRhamSubcomplex.cohomology.mk (basicSubcomplex I G I' M) k) ⟨α, _⟩ ⟨α', _⟩

section Map

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace H₂ G₂] [Group G₂] [LieGroup I₂ ∞ G₂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [MulAction G₂ N]
  [ContMDiffSMul I₂ J ∞ G₂ N]

/-- An equivariant smooth map pulls the forms of the basic subcomplex back to forms of the basic
subcomplex. -/
theorem mapsTo_mpullback_basicSubcomplex {ρ : G → G₂} (hρ : ContMDiff I I₂ ∞ ρ) {f : M → N}
    (hf : ContMDiff I' J ∞ f) (hfρ : ∀ (g : G) x, f (g • x) = ρ g • f x) (k : ℕ) :
    MapsTo (SmoothForm.mpullback (F := ℝ) (k := k) f hf) ((basicSubcomplex I₂ G₂ J N).forms k)
      ((basicSubcomplex I G I' M).forms k) :=
  fun _ hα ↦ mpullback_mem_basicForms hρ hf hfρ hα

/-- The map on basic cohomology induced by a smooth map `f : M → N` that is equivariant along a
smooth map `ρ : G → G₂`. -/
def map {ρ : G → G₂} (hρ : ContMDiff I I₂ ∞ ρ) (f : M → N) (hf : ContMDiff I' J ∞ f)
    (hfρ : ∀ (g : G) x, f (g • x) = ρ g • f x) (k : ℕ) :
    basicCohomology I₂ G₂ J N k →ₗ[ℝ] basicCohomology I G I' M k :=
  DeRhamSubcomplex.map f hf (mapsTo_mpullback_basicSubcomplex hρ hf hfρ) k

/-- The map induced on basic cohomology is the map induced on the cohomology of the basic
subcomplexes. -/
theorem map_def {ρ : G → G₂} (hρ : ContMDiff I I₂ ∞ ρ) (f : M → N) (hf : ContMDiff I' J ∞ f)
    (hfρ : ∀ (g : G) x, f (g • x) = ρ g • f x) (k : ℕ) :
    map hρ f hf hfρ k =
      DeRhamSubcomplex.map f hf (mapsTo_mpullback_basicSubcomplex hρ hf hfρ) k :=
  (rfl)

/-- Equal equivariant maps induce equal maps on basic cohomology, whatever the equivariance data. -/
theorem map_congr {ρ ρ' : G → G₂} (hρ : ContMDiff I I₂ ∞ ρ) (hρ' : ContMDiff I I₂ ∞ ρ')
    {f f' : M → N} (hf : ContMDiff I' J ∞ f) (hf' : ContMDiff I' J ∞ f') (h : f = f')
    (hfρ : ∀ (g : G) x, f (g • x) = ρ g • f x) (hf'ρ' : ∀ (g : G) x, f' (g • x) = ρ' g • f' x)
    (k : ℕ) :
    map hρ f hf hfρ k = map hρ' f' hf' hf'ρ' k :=
  DeRhamSubcomplex.map_congr hf hf' h _ _ k

/-- The induced map sends the class of a closed basic form to the class of its pullback. -/
@[simp]
theorem map_mk {ρ : G → G₂} (hρ : ContMDiff I I₂ ∞ ρ) (f : M → N) (hf : ContMDiff I' J ∞ f)
    (hfρ : ∀ (g : G) x, f (g • x) = ρ g • f x) {k : ℕ} (α : SmoothForm J N ℝ k)
    (hα : α ∈ basicForms I₂ G₂ J N ℝ k) (hdα : mextDerivₗ J k α = 0) :
    map hρ f hf hfρ k (mk I₂ G₂ α hα hdα) =
      mk I G (SmoothForm.mpullback f hf α) (mpullback_mem_basicForms hρ hf hfρ hα)
        (by rw [SmoothForm.mextDerivₗ_mpullback, hdα, map_zero]) := by
  rw [map, mk, DeRhamSubcomplex.map_mk, mk]
  exact congrArg _ (Subtype.ext (DeRhamSubcomplex.coe_closedFormsPullback _ _ _ _ _))

/-- **Homotopy invariance of basic cohomology.** If `Φ : M × [0, 1] → N` is a smooth homotopy
from `f₀` to `f₁` through maps equivariant along a smooth map `ρ : G → G₂`, then `f₀` and `f₁`
induce the same map on basic cohomology. -/
theorem map_eq_of_homotopy {ρ : G → G₂} (hρ : ContMDiff I I₂ ∞ ρ) {f₀ f₁ : M → N}
    (hf₀ : ContMDiff I' J ∞ f₀) (hf₁ : ContMDiff I' J ∞ f₁)
    (hf₀ρ : ∀ (g : G) x, f₀ (g • x) = ρ g • f₀ x) (hf₁ρ : ∀ (g : G) x, f₁ (g • x) = ρ g • f₁ x)
    {Φ : M × Icc (0 : ℝ) 1 → N} (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦρ : ∀ (g : G) x t, Φ (g • x, t) = ρ g • Φ (x, t)) (hΦ₀ : ∀ x, Φ (x, 0) = f₀ x)
    (hΦ₁ : ∀ x, Φ (x, 1) = f₁ x) (k : ℕ) : map hρ f₀ hf₀ hf₀ρ k = map hρ f₁ hf₁ hf₁ρ k :=
  DeRhamSubcomplex.map_eq_of_homotopy hf₀ hf₁ _ _ hΦ hΦ₀ hΦ₁
    (fun _ _ hθ ↦ homotopyOperatorₗ_mpullback_mem_basicForms hρ hΦ hΦρ hθ) k

variable (I G I' M) in
/-- The identity induces the identity on basic cohomology. -/
@[simp]
theorem map_id (k : ℕ) :
    map (I := I) (G := G) (I' := I') (M := M) contMDiff_id id contMDiff_id (fun _ _ ↦ rfl) k =
      LinearMap.id :=
  DeRhamSubcomplex.map_id _ k

variable {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  {G₃ : Type*} [TopologicalSpace G₃] [ChartedSpace H₃ G₃] [Group G₃] [LieGroup I₃ ∞ G₃]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃]
  {K₃ : Type*} [TopologicalSpace K₃] {J₃ : ModelWithCorners ℝ F₃ K₃}
  {P : Type*} [TopologicalSpace P] [ChartedSpace K₃ P] [IsManifold J₃ ∞ P] [MulAction G₃ P]
  [ContMDiffSMul I₃ J₃ ∞ G₃ P]

/-- The map on basic cohomology induced by a composite of equivariant maps is the composite of the
induced maps, in the other order. -/
theorem map_comp {ρ : G → G₂} (hρ : ContMDiff I I₂ ∞ ρ) {ρ' : G₂ → G₃}
    (hρ' : ContMDiff I₂ I₃ ∞ ρ') (f : M → N) (hf : ContMDiff I' J ∞ f)
    (hfρ : ∀ (g : G) x, f (g • x) = ρ g • f x) (f' : N → P) (hf' : ContMDiff J J₃ ∞ f')
    (hf'ρ' : ∀ (g : G₂) y, f' (g • y) = ρ' g • f' y) (k : ℕ) :
    map (hρ'.comp hρ) (f' ∘ f) (hf'.comp hf) (fun g x ↦ by simp [hfρ, hf'ρ']) k =
      map hρ f hf hfρ k ∘ₗ map hρ' f' hf' hf'ρ' k :=
  DeRhamSubcomplex.map_comp f f' hf hf' _ _ _ k

end Map

section Diffeomorph

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [MulAction G N]
  [ContMDiffSMul I J ∞ G N]

/-- A `G`-equivariant diffeomorphism `e : M ≃ N` induces an isomorphism `H_bas(N) ≃ H_bas(M)` on
basic cohomology: pullback along `e`, with inverse pullback along `e.symm`. -/
def equivOfDiffeomorph (e : M ≃ₘ⟮I', J⟯ N) (he : ∀ (g : G) x, e (g • x) = g • e x) (k : ℕ) :
    basicCohomology I G J N k ≃ₗ[ℝ] basicCohomology I G I' M k :=
  LinearEquiv.ofLinearMap (map contMDiff_id e e.contMDiff he k)
    (map contMDiff_id e.symm e.symm.contMDiff (e.symm_apply_smul he) k)
    (by
      rw [← map_comp, ← map_id I G I' M]
      exact map_congr _ _ _ _ (funext e.symm_apply_apply) _ _ k)
    (by
      rw [← map_comp, ← map_id I G J N]
      exact map_congr _ _ _ _ (funext e.apply_symm_apply) _ _ k)

/-- The isomorphism induced by an equivariant diffeomorphism is pullback along it. -/
@[simp]
theorem equivOfDiffeomorph_apply (e : M ≃ₘ⟮I', J⟯ N) (he : ∀ (g : G) x, e (g • x) = g • e x)
    (k : ℕ) (c : basicCohomology I G J N k) :
    equivOfDiffeomorph e he k c = map contMDiff_id e e.contMDiff he k c :=
  (rfl)

/-- The inverse of the isomorphism induced by an equivariant diffeomorphism is pullback along the
inverse diffeomorphism. -/
@[simp]
theorem equivOfDiffeomorph_symm_apply (e : M ≃ₘ⟮I', J⟯ N) (he : ∀ (g : G) x, e (g • x) = g • e x)
    (k : ℕ) (c : basicCohomology I G I' M k) :
    (equivOfDiffeomorph e he k).symm c =
      map contMDiff_id e.symm e.symm.contMDiff (e.symm_apply_smul he) k c :=
  (rfl)

/-- The identity diffeomorphism induces the identity on basic cohomology. -/
@[simp]
theorem equivOfDiffeomorph_refl (k : ℕ) :
    equivOfDiffeomorph (I := I) (G := G) (Diffeomorph.refl I' M ∞) (fun _ _ ↦ by simp) k =
      LinearEquiv.refl ℝ (basicCohomology I G I' M k) :=
  LinearEquiv.ext fun c ↦ by
    -- Pullback along the identity diffeomorphism is pullback along `id`, which is the identity.
    rw [equivOfDiffeomorph_apply,
      map_congr _ contMDiff_id _ contMDiff_id (Diffeomorph.coe_refl I' M ∞) _ (fun _ _ ↦ rfl),
      map_id, LinearMap.id_apply, LinearEquiv.refl_apply]

/-- The inverse of an equivariant diffeomorphism induces the inverse isomorphism. -/
theorem equivOfDiffeomorph_symm (e : M ≃ₘ⟮I', J⟯ N) (he : ∀ (g : G) x, e (g • x) = g • e x)
    (k : ℕ) :
    equivOfDiffeomorph (I := I) e.symm (e.symm_apply_smul he) k =
      (equivOfDiffeomorph e he k).symm :=
  LinearEquiv.ext fun c ↦ by rw [equivOfDiffeomorph_apply, equivOfDiffeomorph_symm_apply]

variable {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃]
  {K₃ : Type*} [TopologicalSpace K₃] {J₃ : ModelWithCorners ℝ F₃ K₃}
  {P : Type*} [TopologicalSpace P] [ChartedSpace K₃ P] [IsManifold J₃ ∞ P] [MulAction G P]
  [ContMDiffSMul I J₃ ∞ G P]

/-- A composite of equivariant diffeomorphisms induces the composite of the isomorphisms, in the
reverse order. -/
theorem equivOfDiffeomorph_trans (e : M ≃ₘ⟮I', J⟯ N) (he : ∀ (g : G) x, e (g • x) = g • e x)
    (e' : N ≃ₘ⟮J, J₃⟯ P) (he' : ∀ (g : G) y, e' (g • y) = g • e' y) (k : ℕ) :
    equivOfDiffeomorph (I := I) (e.trans e') (fun g x ↦ by simp [he, he']) k =
      (equivOfDiffeomorph (I := I) e' he' k).trans (equivOfDiffeomorph e he k) :=
  LinearEquiv.ext fun c ↦ by
    -- Pullback along `e.trans e' = e' ∘ e` is pullback along `e'` followed by pullback along `e`.
    rw [LinearEquiv.trans_apply, equivOfDiffeomorph_apply, equivOfDiffeomorph_apply,
      equivOfDiffeomorph_apply,
      map_congr _ (contMDiff_id.comp contMDiff_id) _ (e'.contMDiff.comp e.contMDiff)
        (Diffeomorph.coe_trans e e') _ (fun g x ↦ by simp [he, he']),
      map_comp contMDiff_id contMDiff_id e e.contMDiff he e' e'.contMDiff he' k,
      LinearMap.comp_apply]

end Diffeomorph

/-! ### Transgression -/

section Transgression

variable [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space M]
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}

/-- If an invariant one-form takes the constant value `c(ξ)` on every fundamental vector field
`ξ_M`, its exterior derivative is basic. -/
theorem _root_.TauCeti.mextDerivₗ_mem_basicForms_of_apply_fundamentalVectorField_eq
    {α : SmoothForm I' M ℝ 1}
    (hinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ) :
    mextDerivₗ I' 1 α ∈ basicForms I G I' M ℝ 2 := by
  refine mem_basicForms_succ.2 ⟨fun g ↦ ?_, fun x ξ v ↦ ?_⟩
  · rw [← SmoothForm.mextDerivₗ_mpullback, hinv]
  · have : T2Space G := I.t2Space_of_lieGroup ∞
    have : LieGroup I 1 G := lieGroupOne
    have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
    have hv : v = ![v 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    rw [hv]
    exact mextDerivₗ_apply_fundamentalVectorField_eq_zero hinv hα ξ x (v 0)

variable [FiniteDimensional ℝ E] in
/-- **The pairing of the derivative of a connection form with an invariant covector is basic.**
Let `A` be a `𝔤`-valued one-form on `M` with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_M) = -ξ`, and let
`ν` be fixed by the coadjoint action. Then `⟨ν, dA⟩` is a basic two-form. -/
theorem _root_.TauCeti.mapCoeff_mextDerivₗ_mem_basicForms_of_connection
    {ν : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν) {A : SmoothForm I' M E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ x (ξ : GroupLieAlgebra I G), A.val x ![fundamentalVectorField I' ξ x] = -ξ) :
    SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) (mextDerivₗ I' 1 A) ∈
      basicForms I G I' M ℝ 2 := by
  -- The pairing `⟨ν, A⟩` is invariant, takes the value `-ν(ξ)` on `ξ_M`, and `d⟨ν, A⟩ = ⟨ν, dA⟩`.
  rw [← SmoothForm.mextDerivₗ_mapCoeff]
  exact mextDerivₗ_mem_basicForms_of_apply_fundamentalVectorField_eq (c := -ν)
    (fun g ↦ Lie.mpullback_mapCoeff_eq_self_of_coadjointRepresentation_eq (hAinv g) (hν g))
    fun x ξ ↦ Lie.mapCoeff_apply_eq_neg_of_apply_eq_neg (hA x ξ) ν

variable [FiniteDimensional ℝ E] in
/-- **The curvature pairings restrict compatibly to a refinement.** Let `A` be a `𝔤`-valued
one-form on `M` with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_M) = -ξ`, and let `ν` be fixed by the
coadjoint action. For smooth maps `σ : X → M`, `τ : Y → M`, `φ : Y → X` and `b : Y → G` with
`b y • σ (φ y) = τ y`, the form `⟨ν, d (τ^* A)⟩` is the pullback along `φ` of `⟨ν, d (σ^* A)⟩`,
although `τ^* A` differs from `φ^* σ^* A` in general. -/
theorem _root_.TauCeti.SmoothForm.mpullback_mapCoeff_mextDerivₗ_mpullback_of_smul_eq
    {F K X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X]
    {F' K' Y : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace K']
    {J' : ModelWithCorners ℝ F' K'} [TopologicalSpace Y] [ChartedSpace K' Y] [IsManifold J' ∞ Y]
    {σ : X → M} {τ : Y → M} {φ : Y → X} {b : Y → G}
    (hσ : ContMDiff J I' ∞ σ) (hτ : ContMDiff J' I' ∞ τ) (hφ : ContMDiff J' J ∞ φ)
    (hb : ContMDiff J' I ∞ b) (h : ∀ y, b y • σ (φ y) = τ y)
    {A : SmoothForm I' M E 1} {ν : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν)
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ x (ξ : GroupLieAlgebra I G), A.val x ![fundamentalVectorField I' ξ x] = -ξ) :
    SmoothForm.mpullback φ hφ (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν)
        (mextDerivₗ J 1 (SmoothForm.mpullback σ hσ A))) =
      SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν)
        (mextDerivₗ J' 1 (SmoothForm.mpullback τ hτ A)) := by
  rw [SmoothForm.mextDerivₗ_mpullback, SmoothForm.mextDerivₗ_mpullback,
    ← SmoothForm.mpullback_mapCoeff, ← SmoothForm.mpullback_mapCoeff]
  exact SmoothForm.mpullback_mpullback_eq_of_smul_eq hσ hτ hφ hb h
    (mapCoeff_mextDerivₗ_mem_basicForms_of_connection hν hAinv hA)

/-- The **transgression** of an invariant one-form `α` taking the constant value `c(ξ)` on every
fundamental vector field `ξ_M`: the class of the closed basic two-form `dα`. It is not zero in
general, since `α` is basic only when `c = 0`. -/
def transgression (α : SmoothForm I' M ℝ 1)
    (hinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ) : basicCohomology I G I' M 2 :=
  mk I G (mextDerivₗ I' 1 α) (mextDerivₗ_mem_basicForms_of_apply_fundamentalVectorField_eq hinv hα)
    (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I' 1) α)

/-- The transgression of `α` is the class of `dα`. -/
theorem transgression_def {α : SmoothForm I' M ℝ 1}
    (hinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ)
    (hbasic : mextDerivₗ I' 1 α ∈ basicForms I G I' M ℝ 2)
    (hclosed : mextDerivₗ I' 2 (mextDerivₗ I' 1 α) = 0) :
    transgression α hinv hα = mk I G (mextDerivₗ I' 1 α) hbasic hclosed :=
  (rfl)

/-- **The transgression depends only on the values on the orbits.** Two invariant one-forms taking
the same constant values `c(ξ)` on the fundamental vector fields differ by a basic one-form, so
their exterior derivatives represent the same basic cohomology class. -/
theorem transgression_eq {α α' : SmoothForm I' M ℝ 1}
    (hinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ)
    (hinv' : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α' = α')
    (hα' : ∀ x ξ, α'.val x ![fundamentalVectorField I' ξ x] = c ξ) :
    transgression α hinv hα = transgression α' hinv' hα' := by
  refine mk_eq_mk_iff.2 ⟨α - α', mem_basicForms_succ.2 ⟨fun g ↦ ?_, fun x ξ v ↦ ?_⟩, ?_⟩
  · rw [map_sub, hinv, hinv']
  · rw [Submodule.coe_sub, Pi.sub_apply, sub_apply, sub_eq_zero,
      Subsingleton.elim v ![], hα, hα']
  · rw [map_sub, add_sub_cancel]

variable [FiniteDimensional ℝ E] in
/-- The class `[⟨ν, dA⟩]` in basic cohomology of the pairing of a coadjoint-fixed covector `ν` with
the derivative of a `𝔤`-valued one-form `A` with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_M) = -ξ`
(`TauCeti.mapCoeff_mextDerivₗ_mem_basicForms_of_connection`). A coadjoint-fixed `ν` vanishes on
brackets, so `⟨ν, dA⟩` is the pairing of `ν` with the curvature of the connection form `A`; for a
torus, `dA` is itself the curvature. -/
def curvaturePairing (ν : Module.Dual ℝ (GroupLieAlgebra I G))
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν) (A : SmoothForm I' M E 1)
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ x (ξ : GroupLieAlgebra I G), A.val x ![fundamentalVectorField I' ξ x] = -ξ) :
    basicCohomology I G I' M 2 :=
  mk I G _ (mapCoeff_mextDerivₗ_mem_basicForms_of_connection hν hAinv hA)
    (SmoothForm.mextDerivₗ_mapCoeff_mextDerivₗ _ A)

section CurvaturePairing

variable [FiniteDimensional ℝ E] {A : SmoothForm I' M E 1}
  {hAinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
    SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A}
  {hA : ∀ x (ξ : GroupLieAlgebra I G), A.val x ![fundamentalVectorField I' ξ x] = -ξ}
  {ν ν' : Module.Dual ℝ (GroupLieAlgebra I G)}

/-- The class `[⟨ν, dA⟩]` is the class of the closed basic form `⟨ν, dA⟩`. -/
theorem curvaturePairing_def (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν) :
    curvaturePairing ν hν A hAinv hA =
      mk I G _ (mapCoeff_mextDerivₗ_mem_basicForms_of_connection hν hAinv hA)
        (SmoothForm.mextDerivₗ_mapCoeff_mextDerivₗ _ A) :=
  (rfl)

/-- The class `[⟨ν, dA⟩]` is additive in the covector `ν`. -/
theorem curvaturePairing_add (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν)
    (hν' : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν' = ν') :
    curvaturePairing (ν + ν') (fun g ↦ by rw [map_add, hν, hν']) A hAinv hA =
      curvaturePairing ν hν A hAinv hA + curvaturePairing ν' hν' A hAinv hA := by
  rw [curvaturePairing, curvaturePairing, curvaturePairing, ← mk_add]
  congr 1
  rw [← LinearMap.add_apply, ← SmoothForm.mapCoeff_add_left]
  exact congrArg (fun L ↦ SmoothForm.mapCoeff (F := E) L (mextDerivₗ I' 1 A))
    (map_add LinearMap.toContinuousLinearMap ν ν')

/-- The class `[⟨ν, dA⟩]` takes differences of covectors to differences. -/
theorem curvaturePairing_sub (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν)
    (hν' : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν' = ν') :
    curvaturePairing (ν - ν') (fun g ↦ by rw [map_sub, hν, hν']) A hAinv hA =
      curvaturePairing ν hν A hAinv hA - curvaturePairing ν' hν' A hAinv hA := by
  rw [eq_sub_iff_add_eq, ← curvaturePairing_add]
  simp only [sub_add_cancel]

/-- The class `[⟨ν, dA⟩]` is homogeneous in the covector `ν`. -/
theorem curvaturePairing_smul (r : ℝ) (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν) :
    curvaturePairing (r • ν) (fun g ↦ by rw [map_smul, hν]) A hAinv hA =
      r • curvaturePairing ν hν A hAinv hA := by
  rw [curvaturePairing, curvaturePairing, ← mk_smul]
  congr 1
  rw [← LinearMap.smul_apply, ← SmoothForm.mapCoeff_smul_left]
  exact congrArg (fun L ↦ SmoothForm.mapCoeff (F := E) L (mextDerivₗ I' 1 A))
    (map_smul LinearMap.toContinuousLinearMap r ν)

/-- The class `[⟨ν, dA⟩]` is zero for the zero covector. -/
@[simp]
theorem curvaturePairing_zero :
    curvaturePairing 0 (fun _ ↦ map_zero _) A hAinv hA = 0 := by
  simpa using curvaturePairing_smul (A := A) (hAinv := hAinv) (hA := hA) 0
    (ν := 0) fun _ ↦ map_zero _

/-- **The class `[⟨ν, dA⟩]` is a transgression.** It is the transgression of the invariant
one-form `⟨ν, A⟩`, which takes the constant value `-ν(ξ)` on every fundamental vector field. -/
theorem curvaturePairing_eq_transgression
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν) :
    curvaturePairing ν hν A hAinv hA =
      transgression (c := -ν) (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) A)
        (fun g ↦ Lie.mpullback_mapCoeff_eq_self_of_coadjointRepresentation_eq (hAinv g) (hν g))
        (fun x ξ ↦ Lie.mapCoeff_apply_eq_neg_of_apply_eq_neg (hA x ξ) ν) := by
  rw [curvaturePairing, transgression]
  congr 1
  exact (SmoothForm.mextDerivₗ_mapCoeff _ _).symm

/-- **The class `[⟨ν, dA⟩]` does not depend on the connection form.** Two `𝔤`-valued one-forms
with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_M) = -ξ` give the same class. -/
theorem curvaturePairing_eq {A' : SmoothForm I' M E 1}
    (hAinv' : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A' =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A')
    (hA' : ∀ x (ξ : GroupLieAlgebra I G), A'.val x ![fundamentalVectorField I' ξ x] = -ξ)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν) :
    curvaturePairing ν hν A hAinv hA = curvaturePairing ν hν A' hAinv' hA' := by
  rw [curvaturePairing_eq_transgression hν, curvaturePairing_eq_transgression hν]
  exact transgression_eq _ _ _ _

end CurvaturePairing

section Naturality

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [J.Boundaryless] {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace K N] [IsManifold J ∞ N] [MulAction G N] [ContMDiffSMul I J ∞ G N]
  {ν : Module.Dual ℝ (GroupLieAlgebra I G)} {f : M → N}

/-- **Naturality of the class `[⟨ν, dA⟩]`.** An equivariant smooth map `f` pulls the class of a
connection form `A` back to the class of the connection form `f^* A`. -/
@[simp]
theorem map_curvaturePairing (hf : ContMDiff I' J ∞ f) (hfG : ∀ (g : G) x, f (g • x) = g • f x)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν) {A : SmoothForm J N E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun y : N ↦ g • y)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ y (ξ : GroupLieAlgebra I G), A.val y ![fundamentalVectorField J ξ y] = -ξ) :
    map contMDiff_id f hf hfG 2 (curvaturePairing ν hν A hAinv hA) =
      curvaturePairing ν hν (SmoothForm.mpullback f hf A)
        (fun g ↦
          haveI := ContMDiffSMul.contMDiffConstSMul I (I' := I') (G := G) (M := M) (n := ∞)
          haveI := ContMDiffSMul.contMDiffConstSMul I (I' := J) (G := G) (M := N) (n := ∞)
          SmoothForm.mpullback_smul_mpullback_eq_mapCoeff_of_map_smul hf (hfG g) (hAinv g))
        (fun x ξ ↦
          (SmoothForm.mpullback_apply_fundamentalVectorField_of_map_smul hf hfG A x ξ).trans
            (hA (f x) ξ)) := by
  rw [curvaturePairing, map_mk, curvaturePairing]
  congr 1
  rw [SmoothForm.mextDerivₗ_mpullback, SmoothForm.mpullback_mapCoeff]

end Naturality

end Transgression

end basicCohomology

end TauCeti
