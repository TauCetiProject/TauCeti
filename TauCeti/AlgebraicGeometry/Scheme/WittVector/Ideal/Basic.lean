/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import TauCeti.AlgebraicGeometry.Scheme.WittVector.Basic
import TauCeti.CategoryTheory.Sites.EpiMono
public import TauCeti.RingTheory.WittVector.Ideal.Basic
public import TauCeti.Topology.Sheaves.Exact

/-!
# Witt ideal sheaves

Let `X` be a scheme, `p` a prime and `I` an ideal sheaf on `X` with closed subscheme
`ι : V(I) ⟶ X`. The *Witt ideal sheaves* of `I` are the kernels
`WI = ker (WO_X → ι_* WO_{V(I)})` and `WₙI = ker (WₙO_X → ι_* WₙO_{V(I)})`, sheaves of abelian
groups on the underlying space of `X`. On an affine open `U` the sections of `WₙO_{V(I)}` are
`Wₙ(Γ(X, U) ⧸ I(U))`, so the sections of `WI` and `WₙI` over `U` are the Witt vectors all of whose
Witt coordinates lie in `I(U)`, the affine Witt ideals `WittVector.ideal` and
`TruncatedWittVector.ideal`. Berthelot, Bloch and Esnault use `WI ⊗ ℚ`, for the ideal `I` of the
boundary of a compactification, to define Witt vector cohomology with compact supports.

Restricting Witt vectors to `V(I)` is surjective on sections over affine opens, since
`Γ(X, U) → Γ(V(I), ι⁻¹ U)` is and Witt vectors of a surjection are surjective. The affine opens
form a basis of the topology, so the restriction maps are epimorphisms of sheaves, and
`0 → WI → WO_X → ι_* WO_{V(I)} → 0` and `0 → WₙI → WₙO_X → ι_* WₙO_{V(I)} → 0` are short exact
sequences of sheaves of abelian groups.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.wittVectorSheafRestrict`,
  `AlgebraicGeometry.Scheme.IdealSheafData.truncatedWittVectorSheafRestrict`: the restrictions
  `WO_X → ι_* WO_{V(I)}` and `WₙO_X → ι_* WₙO_{V(I)}`, as maps of sheaves of abelian groups.
* `AlgebraicGeometry.Scheme.IdealSheafData.wittIdealSheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.truncatedWittIdealSheaf`: the Witt ideal sheaves `WI`
  and `WₙI`, with their inclusions `wittIdealSheafι` and `truncatedWittIdealSheafι` and their
  universal properties `isLimitWittIdealSheafKernelFork` and
  `isLimitTruncatedWittIdealSheafKernelFork`.
* `AlgebraicGeometry.Scheme.IdealSheafData.wittIdealSheafLift`,
  `AlgebraicGeometry.Scheme.IdealSheafData.truncatedWittIdealSheafLift`: the lift through `WI`
  (resp. `WₙI`) of a map into `WO_X` (resp. `WₙO_X`) whose sections are Witt vectors with
  coordinates in the kernel of `Γ(X, U) → Γ(V(I), ι⁻¹ U)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.wittIdealSheafInclusion`: for `I ≤ J`, the
  monomorphism `WI ⟶ WJ` of Witt ideal sheaves over `WO_X`, compatible with identities and
  composition.
* `AlgebraicGeometry.Scheme.IdealSheafData.pushforwardWittVectorSheafMap`: for `I ≤ J`, the
  restriction `ι_* WO_{V(I)} ⟶ ι_* WO_{V(J)}` of Witt vectors from `V(I)` to the smaller closed
  subscheme `V(J)`, compatible with identities and composition. On sections it is the Witt vectors
  of the pullback of functions along the inclusion `V(J) ⟶ V(I)`
  (`AlgebraicGeometry.Scheme.IdealSheafData.pushforwardWittVectorSheafMap_hom_app_apply`).
* `AlgebraicGeometry.Scheme.IdealSheafData.truncatedWittIdealSheafTruncate`,
  `AlgebraicGeometry.Scheme.IdealSheafData.wittIdealSheafTruncate`: the truncations `WₘI → WₙI`
  and `WI → WₙI`, compatible with identities and composition, which form the tower `(WₙI)ₙ` and
  its cone `WI`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.mem_range_wittIdealSheafι_app_iff`,
  `AlgebraicGeometry.Scheme.IdealSheafData.mem_range_truncatedWittIdealSheafι_app_iff`: over every
  open `U`, the sections of `WI` (resp. `WₙI`) form the Witt ideal of the kernel of
  `Γ(X, U) → Γ(V(I), ι⁻¹ U)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.comp_wittVectorSheafRestrict_eq_zero_iff`,
  `AlgebraicGeometry.Scheme.IdealSheafData.comp_truncatedWittVectorSheafRestrict_eq_zero_iff`: a
  map into `WO_X` (resp. `WₙO_X`) vanishes on `V(I)` exactly when its sections over every open are
  sections of `WI` (resp. `WₙI`), the sectionwise way to lift a map through `WI` (resp. `WₙI`).
* `IdealSheafData.mem_range_wittIdealSheafι_app_iff_forall_coeff_mem`,
  `IdealSheafData.mem_range_truncatedWittIdealSheafι_app_iff_forall_coeff_mem`: over an affine
  open `U`, a Witt vector is a section of `WI` (resp. `WₙI`) exactly when all of its Witt
  coordinates lie in `I(U)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.shortExact_wittIdealSheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.shortExact_truncatedWittIdealSheaf`: the short exact
  sequences `0 → WI → WO_X → ι_* WO_{V(I)} → 0` and `0 → WₙI → WₙO_X → ι_* WₙO_{V(I)} → 0`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isZero_wittIdealSheaf_bot`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isIso_wittIdealSheafι_top`: `W(0) = 0` and
  `W(O_X) = WO_X`, and likewise for `Wₙ`.
* `AlgebraicGeometry.Scheme.IdealSheafData.truncatedWittIdealSheafTruncate_hom_app_surjective`,
  `AlgebraicGeometry.Scheme.IdealSheafData.wittIdealSheafTruncate_hom_app_surjective`: the
  truncations `WₘI → WₙI` and `WI → WₙI` are surjective on the sections over every open. They
  supply the surjectivity hypothesis of the criterion for the vanishing of the higher derived
  limits of the tower `(WₙI)ₙ` of sheaves; that criterion also requires the vanishing of the
  higher cohomology of the `WₙI` on a basis of opens, which is not addressed here.

## References

* P. Berthelot, S. Bloch and H. Esnault, *On Witt vector cohomology for singular varieties*,
  Compos. Math. 143 (2007), §2.
* A. Chatzistamatiou and K. Rülling, *Hodge–Witt cohomology and Witt-rational singularities*,
  Doc. Math. 17 (2012), Lemma 4.6.2, for the affine Witt ideals.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable (p : ℕ) [Fact p.Prime] {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The restriction `WO_X → ι_* WO_{V(I)}` of Witt vectors to the closed subscheme
`ι : V(I) ⟶ X` of an ideal sheaf `I`, as a map of sheaves of abelian groups. On sections over `U`
it is `W(Γ(X, U)) → W(Γ(V(I), ι⁻¹ U))`. -/
noncomputable def wittVectorSheafRestrict :
    X.wittVectorAddCommGrpSheaf p ⟶
      (TopCat.Sheaf.pushforward _ I.subschemeι.base).obj
        (I.subscheme.wittVectorAddCommGrpSheaf p) :=
  (sheafCompose _ _).map (I.subschemeι.wittVectorSheafMap p)

/-- On sections over `U`, the restriction is `W(Γ(X, U)) → W(Γ(V(I), ι⁻¹ U))`. This is
not a `simp` lemma: `simp` rewrites the pushforward in the type of its left-hand side. -/
theorem wittVectorSheafRestrict_hom_app_apply (U : X.Opens) (x : WittVector p Γ(X, U)) :
    (I.wittVectorSheafRestrict p).hom.app (op U) x = WittVector.map (I.subschemeι.app U).hom x := by
  -- forgetting the ring structure of `W(f^♯)` gives `W(f^♯)` as a map of abelian groups
  simp only [wittVectorSheafRestrict, sheafCompose_map_hom, Functor.whiskerRight_app,
    Hom.wittVectorSheafMap_hom_app]
  rfl

/-- The restriction `WₙO_X → ι_* WₙO_{V(I)}` of Witt vectors of length `n` to the closed subscheme
`ι : V(I) ⟶ X` of an ideal sheaf `I`, as a map of sheaves of abelian groups. On sections over `U`
it is `Wₙ(Γ(X, U)) → Wₙ(Γ(V(I), ι⁻¹ U))`. -/
noncomputable def truncatedWittVectorSheafRestrict (n : ℕ) :
    X.truncatedWittVectorAddCommGrpSheaf p n ⟶
      (TopCat.Sheaf.pushforward _ I.subschemeι.base).obj
        (I.subscheme.truncatedWittVectorAddCommGrpSheaf p n) :=
  (sheafCompose _ _).map (I.subschemeι.truncatedWittVectorSheafMap p n)

/-- On sections over `U`, the restriction is `Wₙ(Γ(X, U)) → Wₙ(Γ(V(I), ι⁻¹ U))`. This is
not a `simp` lemma: `simp` rewrites the pushforward in the type of its left-hand side. -/
theorem truncatedWittVectorSheafRestrict_hom_app_apply (n : ℕ) (U : X.Opens)
    (x : TruncatedWittVector p n Γ(X, U)) :
    (I.truncatedWittVectorSheafRestrict p n).hom.app (op U) x =
      TruncatedWittVector.map n (I.subschemeι.app U).hom x := by
  -- forgetting the ring structure of `Wₙ(f^♯)` gives `Wₙ(f^♯)` as a map of abelian groups
  simp only [truncatedWittVectorSheafRestrict, sheafCompose_map_hom, Functor.whiskerRight_app,
    Hom.truncatedWittVectorSheafMap_hom_app]
  rfl

/-- The Witt ideal sheaf `WI = ker (WO_X → ι_* WO_{V(I)})` of an ideal sheaf `I`, a sheaf of
abelian groups. Its sections over an affine open `U` are the Witt vectors with all Witt
coordinates in `I(U)` (`mem_range_wittIdealSheafι_app_iff_forall_coeff_mem`). -/
noncomputable def wittIdealSheaf : TopCat.Sheaf AddCommGrpCat.{u} X :=
  kernel (I.wittVectorSheafRestrict p)

/-- The inclusion `WI → WO_X` of the Witt ideal sheaf. -/
noncomputable def wittIdealSheafι : I.wittIdealSheaf p ⟶ X.wittVectorAddCommGrpSheaf p :=
  kernel.ι (I.wittVectorSheafRestrict p)

instance : Mono (I.wittIdealSheafι p) :=
  inferInstanceAs (Mono (kernel.ι (I.wittVectorSheafRestrict p)))

@[reassoc (attr := simp)]
theorem wittIdealSheafι_wittVectorSheafRestrict :
    I.wittIdealSheafι p ≫ I.wittVectorSheafRestrict p = 0 :=
  kernel.condition _

/-- The Witt ideal sheaf `WI` is the kernel of `WO_X → ι_* WO_{V(I)}`. -/
noncomputable def isLimitWittIdealSheafKernelFork :
    IsLimit (KernelFork.ofι _ (I.wittIdealSheafι_wittVectorSheafRestrict p)) :=
  kernelIsKernel _

/-- The Witt ideal sheaf `WₙI = ker (WₙO_X → ι_* WₙO_{V(I)})` of an ideal sheaf `I`, a sheaf of
abelian groups. Its sections over an affine open `U` are the Witt vectors of length `n` with all
Witt coordinates in `I(U)` (`mem_range_truncatedWittIdealSheafι_app_iff_forall_coeff_mem`). -/
noncomputable def truncatedWittIdealSheaf (n : ℕ) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  kernel (I.truncatedWittVectorSheafRestrict p n)

/-- The inclusion `WₙI → WₙO_X` of the Witt ideal sheaf. -/
noncomputable def truncatedWittIdealSheafι (n : ℕ) :
    I.truncatedWittIdealSheaf p n ⟶ X.truncatedWittVectorAddCommGrpSheaf p n :=
  kernel.ι (I.truncatedWittVectorSheafRestrict p n)

instance (n : ℕ) : Mono (I.truncatedWittIdealSheafι p n) :=
  inferInstanceAs (Mono (kernel.ι (I.truncatedWittVectorSheafRestrict p n)))

@[reassoc (attr := simp)]
theorem truncatedWittIdealSheafι_truncatedWittVectorSheafRestrict (n : ℕ) :
    I.truncatedWittIdealSheafι p n ≫ I.truncatedWittVectorSheafRestrict p n = 0 :=
  kernel.condition _

/-- The Witt ideal sheaf `WₙI` is the kernel of `WₙO_X → ι_* WₙO_{V(I)}`. -/
noncomputable def isLimitTruncatedWittIdealSheafKernelFork (n : ℕ) :
    IsLimit (KernelFork.ofι _ (I.truncatedWittIdealSheafι_truncatedWittVectorSheafRestrict p n)) :=
  kernelIsKernel _

/-! ### The short exact sequences -/

/-- Restricting Witt vectors to the closed subscheme `V(I)` is an epimorphism of sheaves: it is
surjective on sections over affine opens. -/
instance : Epi (I.wittVectorSheafRestrict p) :=
  TopCat.Sheaf.epi_of_isBasis X.isBasis_affineOpens _ fun U hU y ↦ by
    obtain ⟨x, rfl⟩ := WittVector.map_surjective (p := p) _ (I.subschemeι_app_surjective ⟨U, hU⟩) y
    exact ⟨x, I.wittVectorSheafRestrict_hom_app_apply p U x⟩

/-- Restricting Witt vectors of length `n` to the closed subscheme `V(I)` is an epimorphism of
sheaves: it is surjective on sections over affine opens. -/
instance (n : ℕ) : Epi (I.truncatedWittVectorSheafRestrict p n) :=
  TopCat.Sheaf.epi_of_isBasis X.isBasis_affineOpens _ fun U hU y ↦ by
    obtain ⟨x, rfl⟩ :=
      TruncatedWittVector.map_surjective (p := p) n _ (I.subschemeι_app_surjective ⟨U, hU⟩) y
    exact ⟨x, I.truncatedWittVectorSheafRestrict_hom_app_apply p n U x⟩

/-- The sequence `0 → WI → WO_X → ι_* WO_{V(I)} → 0` of sheaves of abelian groups is short
exact. -/
theorem shortExact_wittIdealSheaf :
    (ShortComplex.mk _ _ (I.wittIdealSheafι_wittVectorSheafRestrict p)).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (I.isLimitWittIdealSheafKernelFork p)

/-- The sequence `0 → WₙI → WₙO_X → ι_* WₙO_{V(I)} → 0` of sheaves of abelian groups is short
exact. -/
theorem shortExact_truncatedWittIdealSheaf (n : ℕ) :
    (ShortComplex.mk _ _
      (I.truncatedWittIdealSheafι_truncatedWittVectorSheafRestrict p n)).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (I.isLimitTruncatedWittIdealSheafKernelFork p n)

/-! ### Sections of the Witt ideal sheaves -/

/-- Over every open `U`, a Witt vector over `U` is a section of `WI` exactly when all of its Witt
coordinates lie in the kernel of `Γ(X, U) → Γ(V(I), ι⁻¹ U)`. -/
@[simp]
theorem mem_range_wittIdealSheafι_app_iff (U : X.Opens) (x : WittVector p Γ(X, U)) :
    x ∈ ((I.wittIdealSheafι p).hom.app (op U)).hom.range ↔
      x ∈ WittVector.ideal p (RingHom.ker (I.subschemeι.app U).hom) := by
  rw [TopCat.Sheaf.range_app_eq_ker_app (I.shortExact_wittIdealSheaf p).exact,
    ← WittVector.ker_map, RingHom.mem_ker, ← I.wittVectorSheafRestrict_hom_app_apply p U x]
  -- both sides say that `x` is killed by the restriction, read on `W(Γ(X, U))` or on the
  -- definitionally equal sections of `WO_X` as a sheaf of abelian groups
  rfl

/-- Over an affine open `U`, a Witt vector over `U` is a section of `WI` exactly when all of its
Witt coordinates lie in `I(U)`. -/
theorem mem_range_wittIdealSheafι_app_iff_forall_coeff_mem (U : X.affineOpens)
    (x : WittVector p Γ(X, U)) :
    x ∈ ((I.wittIdealSheafι p).hom.app (op (U : X.Opens))).hom.range ↔
      ∀ n, x.coeff n ∈ I.ideal U := by
  rw [mem_range_wittIdealSheafι_app_iff, ker_subschemeι_app, WittVector.mem_ideal_iff]

/-- A map into `WO_X` vanishes after restriction to `V(I)` exactly when, over every open, its
sections are sections of the Witt ideal sheaf `WI`. -/
theorem comp_wittVectorSheafRestrict_eq_zero_iff {F : TopCat.Sheaf AddCommGrpCat.{u} X}
    (f : F ⟶ X.wittVectorAddCommGrpSheaf p) :
    f ≫ I.wittVectorSheafRestrict p = 0 ↔
      ∀ U : X.Opens, (f.hom.app (op U)).hom.range ≤ ((I.wittIdealSheafι p).hom.app (op U)).hom.range
    :=
  TopCat.Sheaf.comp_eq_zero_iff_range_le (I.shortExact_wittIdealSheaf p).exact f

/-- Over every open `U`, a Witt vector of length `n` over `U` is a section of `WₙI` exactly when
all of its Witt coordinates lie in the kernel of `Γ(X, U) → Γ(V(I), ι⁻¹ U)`. -/
@[simp]
theorem mem_range_truncatedWittIdealSheafι_app_iff (n : ℕ) (U : X.Opens)
    (x : TruncatedWittVector p n Γ(X, U)) :
    x ∈ ((I.truncatedWittIdealSheafι p n).hom.app (op U)).hom.range ↔
      x ∈ TruncatedWittVector.ideal p n (RingHom.ker (I.subschemeι.app U).hom) := by
  rw [TopCat.Sheaf.range_app_eq_ker_app (I.shortExact_truncatedWittIdealSheaf p n).exact,
    ← TruncatedWittVector.ker_map, RingHom.mem_ker,
    ← I.truncatedWittVectorSheafRestrict_hom_app_apply p n U x]
  -- both sides say that `x` is killed by the restriction, read on `Wₙ(Γ(X, U))` or on the
  -- definitionally equal sections of `WₙO_X` as a sheaf of abelian groups
  rfl

/-- Over an affine open `U`, a Witt vector of length `n` over `U` is a section of `WₙI` exactly
when all of its Witt coordinates lie in `I(U)`. -/
theorem mem_range_truncatedWittIdealSheafι_app_iff_forall_coeff_mem (n : ℕ) (U : X.affineOpens)
    (x : TruncatedWittVector p n Γ(X, U)) :
    x ∈ ((I.truncatedWittIdealSheafι p n).hom.app (op (U : X.Opens))).hom.range ↔
      ∀ i, x.coeff i ∈ I.ideal U := by
  rw [mem_range_truncatedWittIdealSheafι_app_iff, ker_subschemeι_app,
    TruncatedWittVector.mem_ideal_iff]

/-- A map into `WₙO_X` vanishes after restriction to `V(I)` exactly when, over every open, its
sections are sections of the Witt ideal sheaf `WₙI`. -/
theorem comp_truncatedWittVectorSheafRestrict_eq_zero_iff (n : ℕ)
    {F : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ X.truncatedWittVectorAddCommGrpSheaf p n) :
    f ≫ I.truncatedWittVectorSheafRestrict p n = 0 ↔
      ∀ U : X.Opens, (f.hom.app (op U)).hom.range ≤
        ((I.truncatedWittIdealSheafι p n).hom.app (op U)).hom.range :=
  TopCat.Sheaf.comp_eq_zero_iff_range_le (I.shortExact_truncatedWittIdealSheaf p n).exact f

/-! ### Lifting maps into the Witt ideal sheaves -/

/-- A map of sheaves `F ⟶ WO_X` whose sections are Witt vectors with all coordinates in the kernel
of `Γ(X, U) → Γ(V(I), ι⁻¹ U)` lifts through `WI ⟶ WO_X`. -/
noncomputable def wittIdealSheafLift {F : TopCat.Sheaf AddCommGrpCat.{u} X}
    (f : F ⟶ X.wittVectorAddCommGrpSheaf p)
    (hf : ∀ (U : X.Opens) (x : F.obj.obj (op U)),
      f.hom.app (op U) x ∈ WittVector.ideal p (RingHom.ker (I.subschemeι.app U).hom)) :
    F ⟶ I.wittIdealSheaf p :=
  (KernelFork.IsLimit.lift' (I.isLimitWittIdealSheafKernelFork p) f <|
    (I.comp_wittVectorSheafRestrict_eq_zero_iff p f).2 fun U _ ⟨x, hx⟩ ↦
      hx ▸ (I.mem_range_wittIdealSheafι_app_iff p U _).2 (hf U x)).val

@[reassoc (attr := simp)]
theorem wittIdealSheafLift_wittIdealSheafι {F : TopCat.Sheaf AddCommGrpCat.{u} X}
    (f : F ⟶ X.wittVectorAddCommGrpSheaf p)
    (hf : ∀ (U : X.Opens) (x : F.obj.obj (op U)),
      f.hom.app (op U) x ∈ WittVector.ideal p (RingHom.ker (I.subschemeι.app U).hom)) :
    I.wittIdealSheafLift p f hf ≫ I.wittIdealSheafι p = f :=
  (KernelFork.IsLimit.lift' _ _ _).property

/-- A map of sheaves `F ⟶ WₙO_X` whose sections are Witt vectors with all coordinates in the
kernel of `Γ(X, U) → Γ(V(I), ι⁻¹ U)` lifts through `WₙI ⟶ WₙO_X`. -/
noncomputable def truncatedWittIdealSheafLift (n : ℕ) {F : TopCat.Sheaf AddCommGrpCat.{u} X}
    (f : F ⟶ X.truncatedWittVectorAddCommGrpSheaf p n)
    (hf : ∀ (U : X.Opens) (x : F.obj.obj (op U)),
      f.hom.app (op U) x ∈ TruncatedWittVector.ideal p n (RingHom.ker (I.subschemeι.app U).hom)) :
    F ⟶ I.truncatedWittIdealSheaf p n :=
  (KernelFork.IsLimit.lift' (I.isLimitTruncatedWittIdealSheafKernelFork p n) f <|
    (I.comp_truncatedWittVectorSheafRestrict_eq_zero_iff p n f).2 fun U _ ⟨x, hx⟩ ↦
      hx ▸ (I.mem_range_truncatedWittIdealSheafι_app_iff p n U _).2 (hf U x)).val

@[reassoc (attr := simp)]
theorem truncatedWittIdealSheafLift_truncatedWittIdealSheafι (n : ℕ)
    {F : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ X.truncatedWittVectorAddCommGrpSheaf p n)
    (hf : ∀ (U : X.Opens) (x : F.obj.obj (op U)),
      f.hom.app (op U) x ∈ TruncatedWittVector.ideal p n (RingHom.ker (I.subschemeι.app U).hom)) :
    I.truncatedWittIdealSheafLift p n f hf ≫ I.truncatedWittIdealSheafι p n = f :=
  (KernelFork.IsLimit.lift' _ _ _).property

/-! ### Inclusions of Witt ideal sheaves -/

/-- The inclusion `WI ⟶ WJ` of Witt ideal sheaves for ideal sheaves `I ≤ J`: both are subsheaves
of `WO_X`, and a Witt vector with coordinates vanishing on `V(I)` vanishes on `V(J) ⊆ V(I)`. -/
noncomputable def wittIdealSheafInclusion {I J : X.IdealSheafData} (h : I ≤ J) :
    I.wittIdealSheaf p ⟶ J.wittIdealSheaf p :=
  (KernelFork.IsLimit.lift' (J.isLimitWittIdealSheafKernelFork p) (I.wittIdealSheafι p) <|
    (J.comp_wittVectorSheafRestrict_eq_zero_iff p _).2 fun U y hy ↦
      (J.mem_range_wittIdealSheafι_app_iff p U y).2 <| WittVector.ideal_mono
        (by
          -- `V(J) ⟶ X` factors through `V(I) ⟶ X`, so on sections over `U` it is
          -- `I.subschemeι.app U` followed by `(inclusion h).app _` (`Scheme.Hom.comp_app`, which
          -- holds by `rfl`), and it kills every section that `I.subschemeι.app U` kills
          rw [← inclusion_subschemeι h]
          exact fun a ha ↦ (congrArg ((inclusion h).app _).hom ha).trans (map_zero _))
        ((I.mem_range_wittIdealSheafι_app_iff p U y).1 hy)).val

@[reassoc (attr := simp)]
theorem wittIdealSheafInclusion_wittIdealSheafι {I J : X.IdealSheafData} (h : I ≤ J) :
    wittIdealSheafInclusion p h ≫ J.wittIdealSheafι p = I.wittIdealSheafι p :=
  (KernelFork.IsLimit.lift' _ _ _).property

instance {I J : X.IdealSheafData} (h : I ≤ J) : Mono (wittIdealSheafInclusion p h) :=
  mono_of_mono_fac (wittIdealSheafInclusion_wittIdealSheafι p h)

/-- The inclusion `WI ⟶ WI` is the identity. -/
@[simp]
theorem wittIdealSheafInclusion_refl : wittIdealSheafInclusion p (le_refl I) = 𝟙 _ := by
  rw [← cancel_mono (I.wittIdealSheafι p), wittIdealSheafInclusion_wittIdealSheafι,
    Category.id_comp]

/-- The inclusions `WI ⟶ WJ ⟶ WK` compose to the inclusion `WI ⟶ WK`. -/
@[reassoc (attr := simp)]
theorem wittIdealSheafInclusion_comp {I J K : X.IdealSheafData} (h₁ : I ≤ J) (h₂ : J ≤ K) :
    wittIdealSheafInclusion p h₁ ≫ wittIdealSheafInclusion p h₂ =
      wittIdealSheafInclusion p (h₁.trans h₂) := by
  rw [← cancel_mono (K.wittIdealSheafι p), Category.assoc]
  simp only [wittIdealSheafInclusion_wittIdealSheafι]

/-! ### Restricting Witt vectors between closed subschemes -/

/-- For `I ≤ J`, the Witt vectors with coordinates in `I` restrict to zero on `V(J)`. -/
@[reassoc (attr := simp)]
theorem wittIdealSheafι_wittVectorSheafRestrict_of_le {I J : X.IdealSheafData} (h : I ≤ J) :
    I.wittIdealSheafι p ≫ J.wittVectorSheafRestrict p = 0 := by
  rw [← wittIdealSheafInclusion_wittIdealSheafι p h, Category.assoc,
    wittIdealSheafι_wittVectorSheafRestrict, comp_zero]

/-- For ideal sheaves `I ≤ J`, restricting Witt vectors from the closed subscheme `V(I)` to the
smaller closed subscheme `V(J)`, as the map `ι_* WO_{V(I)} ⟶ ι_* WO_{V(J)}` of sheaves of abelian
groups on `X`. Restricting from `X` to `V(I)` and then to `V(J)` is restricting from `X` to `V(J)`
(`wittVectorSheafRestrict_pushforwardWittVectorSheafMap`), and this determines the map, since
`WO_X ⟶ ι_* WO_{V(I)}` is an epimorphism. -/
noncomputable def pushforwardWittVectorSheafMap {I J : X.IdealSheafData} (h : I ≤ J) :
    (TopCat.Sheaf.pushforward _ I.subschemeι.base).obj (I.subscheme.wittVectorAddCommGrpSheaf p) ⟶
      (TopCat.Sheaf.pushforward _ J.subschemeι.base).obj
        (J.subscheme.wittVectorAddCommGrpSheaf p) :=
  (CokernelCofork.IsColimit.desc' (I.shortExact_wittIdealSheaf p).gIsCokernel
    (J.wittVectorSheafRestrict p) (wittIdealSheafι_wittVectorSheafRestrict_of_le p h)).val

/-- Restricting Witt vectors from `X` to `V(I)` and then to `V(J)` is restricting them from `X`
to `V(J)`. -/
@[reassoc (attr := simp)]
theorem wittVectorSheafRestrict_pushforwardWittVectorSheafMap {I J : X.IdealSheafData}
    (h : I ≤ J) :
    I.wittVectorSheafRestrict p ≫ pushforwardWittVectorSheafMap p h =
      J.wittVectorSheafRestrict p :=
  (CokernelCofork.IsColimit.desc' (I.shortExact_wittIdealSheaf p).gIsCokernel _
    (wittIdealSheafι_wittVectorSheafRestrict_of_le p h)).property

instance {I J : X.IdealSheafData} (h : I ≤ J) : Epi (pushforwardWittVectorSheafMap p h) :=
  epi_of_epi_fac (wittVectorSheafRestrict_pushforwardWittVectorSheafMap p h)

/-- Restricting Witt vectors from `V(I)` to itself is the identity. -/
@[simp]
theorem pushforwardWittVectorSheafMap_refl :
    pushforwardWittVectorSheafMap p (le_refl I) = 𝟙 _ := by
  rw [← cancel_epi (I.wittVectorSheafRestrict p),
    wittVectorSheafRestrict_pushforwardWittVectorSheafMap, Category.comp_id]

/-- Restricting Witt vectors from `V(I)` to `V(J)` and then to `V(K)` is restricting them from
`V(I)` to `V(K)`. -/
@[reassoc (attr := simp)]
theorem pushforwardWittVectorSheafMap_comp {I J K : X.IdealSheafData} (h₁ : I ≤ J) (h₂ : J ≤ K) :
    pushforwardWittVectorSheafMap p h₁ ≫ pushforwardWittVectorSheafMap p h₂ =
      pushforwardWittVectorSheafMap p (h₁.trans h₂) := by
  rw [← cancel_epi (I.wittVectorSheafRestrict p)]
  simp only [wittVectorSheafRestrict_pushforwardWittVectorSheafMap_assoc,
    wittVectorSheafRestrict_pushforwardWittVectorSheafMap]

/-- Let `j : Z ⟶ V(I)` be a morphism with composite `k : Z ⟶ X`, and `φ : ι_* WO_{V(I)} ⟶ k_* WO_Z`
a map whose composite with the restriction `WO_X ⟶ ι_* WO_{V(I)}` is `W(k^♯)`. On sections over
`U`, `φ` is `W(j^♯)`. -/
private theorem hom_app_apply_of_wittVectorSheafRestrict_comp {I : X.IdealSheafData}
    {Z : Scheme.{u}} {k : Z ⟶ X} (j : Z ⟶ I.subscheme) (hj : j ≫ I.subschemeι = k)
    (φ : (TopCat.Sheaf.pushforward _ I.subschemeι.base).obj
        (I.subscheme.wittVectorAddCommGrpSheaf p) ⟶
      (TopCat.Sheaf.pushforward _ k.base).obj (Z.wittVectorAddCommGrpSheaf p))
    (hφ : I.wittVectorSheafRestrict p ≫ φ = (sheafCompose _ _).map (k.wittVectorSheafMap p))
    (U : X.Opens) (s : WittVector p Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U)) :
    φ.hom.app (op U) s = WittVector.map (j.appLE (I.subschemeι ⁻¹ᵁ U) (k ⁻¹ᵁ U)
      (le_of_eq (by rw [← Scheme.Hom.comp_preimage, hj]))).hom s := by
  subst hj
  -- Since the restriction is an epimorphism, `φ` is determined by `hφ`, so it is `W(j^♯)` pushed
  -- forward along `ι` and viewed as a map of sheaves of abelian groups. The `exact` step below
  -- uses three identifications that hold by definition but have no rewrite lemma:
  -- `wittVectorSheafRestrict` is `(sheafCompose _ _).map W(ι^♯)`, the pushforward along `j ≫ ι`
  -- is the pushforward along `j` followed by the pushforward along `ι`, and forgetting the ring
  -- structure (`sheafCompose`) commutes with pushforward.
  obtain rfl : φ = (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u} ⋙
      forget₂ RingCat AddCommGrpCat)).map
        ((TopCat.Sheaf.pushforward _ I.subschemeι.base).map (j.wittVectorSheafMap p)) := by
    refine (cancel_epi (I.wittVectorSheafRestrict p)).1 (hφ.trans ?_)
    exact (congrArg (sheafCompose _ _).map (Hom.wittVectorSheafMap_comp p j I.subschemeι)).trans
      ((sheafCompose _ _).map_comp _ _)
  -- On sections, the map is `W(j^♯)`, and `j^♯` is the `appLE` of `j`.
  rw [sheafCompose_map_hom, Functor.whiskerRight_app, TopCat.Sheaf.pushforward_map,
    TopCat.Presheaf.pushforward_map_app', Hom.wittVectorSheafMap_hom_app]
  exact congrArg (fun f ↦ WittVector.map (CommRingCat.Hom.hom f) s)
    (Scheme.Hom.appLE_eq_app j).symm

/-- On sections over `U`, restricting Witt vectors from `V(I)` to `V(J)` is
`W(Γ(V(I), ι⁻¹ U)) → W(Γ(V(J), ι⁻¹ U))`, the Witt vectors of the pullback of functions along the
inclusion `V(J) ⟶ V(I)`. -/
theorem pushforwardWittVectorSheafMap_hom_app_apply {I J : X.IdealSheafData} (h : I ≤ J)
    (U : X.Opens) (s : WittVector p Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U)) :
    (pushforwardWittVectorSheafMap p h).hom.app (op U) s =
      WittVector.map ((inclusion h).appLE (I.subschemeι ⁻¹ᵁ U) (J.subschemeι ⁻¹ᵁ U)
        (le_of_eq (by rw [← Scheme.Hom.comp_preimage, inclusion_subschemeι]))).hom s :=
  hom_app_apply_of_wittVectorSheafRestrict_comp p (inclusion h) (inclusion_subschemeι h) _
    (wittVectorSheafRestrict_pushforwardWittVectorSheafMap p h) U s

/-! ### Truncations of Witt ideal sheaves -/

/-- The truncation `WₘI → WₙI` of Witt ideal sheaves for `n ≤ m`: truncating keeps the Witt
coordinates in `I`. -/
noncomputable def truncatedWittIdealSheafTruncate {m n : ℕ} (h : n ≤ m) :
    I.truncatedWittIdealSheaf p m ⟶ I.truncatedWittIdealSheaf p n :=
  I.truncatedWittIdealSheafLift p n
    (I.truncatedWittIdealSheafι p m ≫ X.truncatedWittVectorAddCommGrpSheafTruncate p h)
    fun U x ↦
      -- the truncation of sheaves does not unfold, so its value on sections is rewritten by its
      -- `_hom_app_apply` lemma before the ring-level statement applies
      (congrArg (· ∈ TruncatedWittVector.ideal p n (RingHom.ker (I.subschemeι.app U).hom))
        (X.truncatedWittVectorAddCommGrpSheafTruncate_hom_app_apply p h U
          ((I.truncatedWittIdealSheafι p m).hom.app (op U) x))).mpr <|
      (TruncatedWittVector.map_truncate_ideal h _).le <| Ideal.mem_map_of_mem _ <|
        (I.mem_range_truncatedWittIdealSheafι_app_iff p m U _).1 ⟨x, rfl⟩

@[reassoc (attr := simp)]
theorem truncatedWittIdealSheafTruncate_truncatedWittIdealSheafι {m n : ℕ} (h : n ≤ m) :
    I.truncatedWittIdealSheafTruncate p h ≫ I.truncatedWittIdealSheafι p n =
      I.truncatedWittIdealSheafι p m ≫ X.truncatedWittVectorAddCommGrpSheafTruncate p h :=
  truncatedWittIdealSheafLift_truncatedWittIdealSheafι ..

/-- Over every open, the truncation `WₘI → WₙI` is the truncation of the underlying Witt
vectors. -/
@[simp]
theorem truncatedWittIdealSheafι_app_truncatedWittIdealSheafTruncate_app {m n : ℕ} (h : n ≤ m)
    (U : X.Opens) (x : (I.truncatedWittIdealSheaf p m).obj.obj (op U)) :
    (I.truncatedWittIdealSheafι p n).hom.app (op U)
        ((I.truncatedWittIdealSheafTruncate p h).hom.app (op U) x) =
      TruncatedWittVector.truncate (p := p) (R := Γ(X, U)) h
        ((I.truncatedWittIdealSheafι p m).hom.app (op U) x) :=
  congr(($(I.truncatedWittIdealSheafTruncate_truncatedWittIdealSheafι p h)).hom.app (op U) x).trans
    (X.truncatedWittVectorAddCommGrpSheafTruncate_hom_app_apply p h U _)

/-- The truncation `WI → WₙI` of Witt ideal sheaves: truncating keeps the Witt coordinates
in `I`. -/
noncomputable def wittIdealSheafTruncate (n : ℕ) :
    I.wittIdealSheaf p ⟶ I.truncatedWittIdealSheaf p n :=
  I.truncatedWittIdealSheafLift p n (I.wittIdealSheafι p ≫ X.wittVectorAddCommGrpSheafTruncate p n)
    fun U x ↦
      -- the truncation of sheaves does not unfold, so its value on sections is rewritten by its
      -- `_hom_app_apply` lemma before the ring-level statement applies
      (congrArg (· ∈ TruncatedWittVector.ideal p n (RingHom.ker (I.subschemeι.app U).hom))
        (X.wittVectorAddCommGrpSheafTruncate_hom_app_apply p n U
          ((I.wittIdealSheafι p).hom.app (op U) x))).mpr <|
      (TruncatedWittVector.map_wittVector_truncate_ideal n _).le <| Ideal.mem_map_of_mem _ <|
        (I.mem_range_wittIdealSheafι_app_iff p U _).1 ⟨x, rfl⟩

@[reassoc (attr := simp)]
theorem wittIdealSheafTruncate_truncatedWittIdealSheafι (n : ℕ) :
    I.wittIdealSheafTruncate p n ≫ I.truncatedWittIdealSheafι p n =
      I.wittIdealSheafι p ≫ X.wittVectorAddCommGrpSheafTruncate p n :=
  truncatedWittIdealSheafLift_truncatedWittIdealSheafι ..

/-- Over every open, the truncation `WI → WₙI` is the truncation of the underlying Witt
vectors. -/
@[simp]
theorem truncatedWittIdealSheafι_app_wittIdealSheafTruncate_app (n : ℕ) (U : X.Opens)
    (x : (I.wittIdealSheaf p).obj.obj (op U)) :
    (I.truncatedWittIdealSheafι p n).hom.app (op U)
        ((I.wittIdealSheafTruncate p n).hom.app (op U) x) =
      WittVector.truncate (p := p) (R := Γ(X, U)) n ((I.wittIdealSheafι p).hom.app (op U) x) :=
  congr(($(I.wittIdealSheafTruncate_truncatedWittIdealSheafι p n)).hom.app (op U) x).trans
    (X.wittVectorAddCommGrpSheafTruncate_hom_app_apply p n U _)

/-- The truncation `WₙI → WₙI` of Witt ideal sheaves is the identity. -/
@[simp]
theorem truncatedWittIdealSheafTruncate_refl (n : ℕ) :
    I.truncatedWittIdealSheafTruncate p (le_refl n) = 𝟙 _ := by
  rw [← cancel_mono (I.truncatedWittIdealSheafι p n)]
  simp

/-- The truncations `WₗI → WₘI → WₙI` of Witt ideal sheaves compose to the truncation
`WₗI → WₙI`. -/
@[reassoc (attr := simp)]
theorem truncatedWittIdealSheafTruncate_comp {l m n : ℕ} (h₁ : m ≤ l) (h₂ : n ≤ m) :
    I.truncatedWittIdealSheafTruncate p h₁ ≫ I.truncatedWittIdealSheafTruncate p h₂ =
      I.truncatedWittIdealSheafTruncate p (h₂.trans h₁) := by
  rw [← cancel_mono (I.truncatedWittIdealSheafι p n)]
  simp [Category.assoc]

/-- The truncations `WI → WₘI → WₙI` of Witt ideal sheaves compose to the truncation `WI → WₙI`. -/
@[reassoc (attr := simp)]
theorem wittIdealSheafTruncate_truncatedWittIdealSheafTruncate {m n : ℕ} (h : n ≤ m) :
    I.wittIdealSheafTruncate p m ≫ I.truncatedWittIdealSheafTruncate p h =
      I.wittIdealSheafTruncate p n := by
  rw [← cancel_mono (I.truncatedWittIdealSheafι p n)]
  simp [Category.assoc]

/-! ### Surjectivity of the truncations -/

/-- Over every open, the truncation `WₘI → WₙI` of Witt ideal sheaves is surjective on sections:
a Witt vector of length `n` with coordinates in `I` extends by zeros. -/
theorem truncatedWittIdealSheafTruncate_hom_app_surjective {m n : ℕ} (h : n ≤ m) (U : X.Opens) :
    Function.Surjective ((I.truncatedWittIdealSheafTruncate p h).hom.app (op U)) := by
  intro y
  have hy := (TruncatedWittVector.map_truncate_ideal h _).ge
    ((I.mem_range_truncatedWittIdealSheafι_app_iff p n U _).1 ⟨y, rfl⟩)
  obtain ⟨z, hz, hzy⟩ :=
    (Ideal.mem_map_iff_of_surjective _ (TruncatedWittVector.truncate_surjective h)).1 hy
  obtain ⟨x, rfl⟩ := (I.mem_range_truncatedWittIdealSheafι_app_iff p m U z).2 hz
  exact ⟨x, Sheaf.injective_app_of_mono (I.truncatedWittIdealSheafι p n) (op U)
    ((I.truncatedWittIdealSheafι_app_truncatedWittIdealSheafTruncate_app p h U x).trans hzy)⟩

/-- Over every open, the truncation `WI → WₙI` of Witt ideal sheaves is surjective on sections:
a Witt vector of length `n` with coordinates in `I` extends by zeros. -/
theorem wittIdealSheafTruncate_hom_app_surjective (n : ℕ) (U : X.Opens) :
    Function.Surjective ((I.wittIdealSheafTruncate p n).hom.app (op U)) := by
  intro y
  have hy := (TruncatedWittVector.map_wittVector_truncate_ideal n _).ge
    ((I.mem_range_truncatedWittIdealSheafι_app_iff p n U _).1 ⟨y, rfl⟩)
  obtain ⟨z, hz, hzy⟩ :=
    (Ideal.mem_map_iff_of_surjective _ (WittVector.truncate_surjective p n _)).1 hy
  obtain ⟨x, rfl⟩ := (I.mem_range_wittIdealSheafι_app_iff p U z).2 hz
  exact ⟨x, Sheaf.injective_app_of_mono (I.truncatedWittIdealSheafι p n) (op U)
    ((I.truncatedWittIdealSheafι_app_wittIdealSheafTruncate_app p n U x).trans hzy)⟩

/-- The truncation `WₘI → WₙI` of Witt ideal sheaves is an epimorphism. -/
instance epi_truncatedWittIdealSheafTruncate {m n : ℕ} (h : n ≤ m) :
    Epi (I.truncatedWittIdealSheafTruncate p h) :=
  TopCat.Sheaf.epi_of_isBasis X.isBasis_affineOpens _ fun U _ ↦
    I.truncatedWittIdealSheafTruncate_hom_app_surjective p h U

/-- The truncation `WI → WₙI` of Witt ideal sheaves is an epimorphism. -/
instance epi_wittIdealSheafTruncate (n : ℕ) : Epi (I.wittIdealSheafTruncate p n) :=
  TopCat.Sheaf.epi_of_isBasis X.isBasis_affineOpens _ fun U _ ↦
    I.wittIdealSheafTruncate_hom_app_surjective p n U

/-! ### The zero and the unit ideal sheaf -/

variable {p}

/-- For the zero ideal sheaf, `V(0) = X` and restricting Witt vectors to `V(0)` is injective. -/
instance : Mono ((⊥ : X.IdealSheafData).wittVectorSheafRestrict p) :=
  Sheaf.mono_of_injective _ fun ⟨U⟩ x y hxy ↦ WittVector.map_injective _
    (ConcreteCategory.bijective_of_isIso ((⊥ : X.IdealSheafData).subschemeι.app U)).injective <|
    ((wittVectorSheafRestrict_hom_app_apply p ⊥ U x).symm.trans hxy).trans
      (wittVectorSheafRestrict_hom_app_apply p ⊥ U y)

/-- For the zero ideal sheaf, `V(0) = X` and restricting Witt vectors of length `n` to `V(0)` is
injective. -/
instance (n : ℕ) : Mono ((⊥ : X.IdealSheafData).truncatedWittVectorSheafRestrict p n) :=
  Sheaf.mono_of_injective _ fun ⟨U⟩ x y hxy ↦ TruncatedWittVector.map_injective (p := p) n _
    (ConcreteCategory.bijective_of_isIso ((⊥ : X.IdealSheafData).subschemeι.app U)).injective <|
    ((truncatedWittVectorSheafRestrict_hom_app_apply p ⊥ n U x).symm.trans hxy).trans
      (truncatedWittVectorSheafRestrict_hom_app_apply p ⊥ n U y)

/-- The Witt ideal sheaf of the zero ideal sheaf vanishes: `W(0) = 0`. -/
theorem isZero_wittIdealSheaf_bot : IsZero ((⊥ : X.IdealSheafData).wittIdealSheaf p) :=
  isZero_kernel_of_mono _

/-- The Witt ideal sheaf of length `n` of the zero ideal sheaf vanishes: `Wₙ(0) = 0`. -/
theorem isZero_truncatedWittIdealSheaf_bot (n : ℕ) :
    IsZero ((⊥ : X.IdealSheafData).truncatedWittIdealSheaf p n) :=
  isZero_kernel_of_mono _

/-- For the unit ideal sheaf, `V(O_X)` is empty, so restricting Witt vectors to it is zero. -/
theorem wittVectorSheafRestrict_top : (⊤ : X.IdealSheafData).wittVectorSheafRestrict p = 0 := by
  ext U x
  -- the sections of `WO` over the empty scheme `V(O_X)` are Witt vectors over the zero ring
  exact WittVector.ext (p := p) fun n ↦
    Subsingleton.elim (α := Γ(_, (⊤ : X.IdealSheafData).subschemeι ⁻¹ᵁ U.unop)) _ _

/-- For the unit ideal sheaf, `V(O_X)` is empty, so restricting Witt vectors of length `n` to it is
zero. -/
theorem truncatedWittVectorSheafRestrict_top (n : ℕ) :
    (⊤ : X.IdealSheafData).truncatedWittVectorSheafRestrict p n = 0 := by
  ext U x
  -- the sections of `WₙO` over the empty scheme `V(O_X)` are Witt vectors over the zero ring
  exact TruncatedWittVector.ext (p := p) fun i ↦
    Subsingleton.elim (α := Γ(_, (⊤ : X.IdealSheafData).subschemeι ⁻¹ᵁ U.unop)) _ _

/-- The Witt ideal sheaf of the unit ideal sheaf is everything: `W(O_X) = WO_X`. -/
instance isIso_wittIdealSheafι_top : IsIso ((⊤ : X.IdealSheafData).wittIdealSheafι p) :=
  kernel.ι_of_zero (wittVectorSheafRestrict_top)

/-- The Witt ideal sheaf of length `n` of the unit ideal sheaf is everything: `Wₙ(O_X) = WₙO_X`. -/
instance isIso_truncatedWittIdealSheafι_top (n : ℕ) :
    IsIso ((⊤ : X.IdealSheafData).truncatedWittIdealSheafι p n) :=
  kernel.ι_of_zero (truncatedWittVectorSheafRestrict_top n)

end AlgebraicGeometry.Scheme.IdealSheafData
