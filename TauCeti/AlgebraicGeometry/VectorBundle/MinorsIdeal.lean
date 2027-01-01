/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame
import TauCeti.RingTheory.FittingIdeal.ExteriorPower
import TauCeti.RingTheory.FittingIdeal.Matrix
import TauCeti.RingTheory.FittingIdeal.Span
import TauCeti.Topology.Sets.OpenCover

/-!
# Minors and rank loci of maps of vector bundles

Let `φ : M ⟶ N` be a morphism of `𝒪_X`-modules on a scheme `X`, with `M` quasi-coherent and `N`
finite locally free. Over an affine open `U`, the `p × p` minors of `φ` are the determinants
`det (f j (φ (s i)))` for linear functionals `f j` on `Γ(N, U)` and sections `s i` of `M`. The
ideals they generate glue to a quasi-coherent ideal sheaf `φ.minorsIdeal hN p`, whose formation
commutes with arbitrary base change. If `M` and `N` have finite bases over `U`, it is generated
there by the `p × p` minors of the matrix of `φ`.

The closed subscheme cut out by the `(r + 1) × (r + 1)` minors is the locus `φ.rankLocus hN r` where
`φ` has rank at most `r`. A morphism `g : T ⟶ X` factors through it exactly when the
`(r + 1) × (r + 1)` minors of `g^* φ` are zero as functions on `T`. This is stronger than a bound on
the rank at every point of `T`: multiplication by a nonzero function `ε` with `ε ^ 2 = 0` has rank
zero at every point, but its `1 × 1` minor `ε` is not zero.

If `N` has constant rank `n`, the Fitting ideals `Fitt_k(coker φ)` are the ideals of minors of size
`n - k`. The definition by minors needs no assumption on the rank of `N`.

The clopen locus `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rankLocus`, where the rank of
one vector bundle takes a given value, is a different notion.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.Hom.minorsIdeal`: the ideal sheaf of `p × p` minors of `φ`.
* `AlgebraicGeometry.Scheme.Modules.Hom.rankLocus`: the closed subscheme where `φ` has rank at most
  `r`, with its inclusion `AlgebraicGeometry.Scheme.Modules.Hom.rankLocusι`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.Hom.minorsIdeal_ideal_eq_span_det`: the ideal of minors in
  terms of a matrix of `φ`.
* `AlgebraicGeometry.Scheme.Modules.Hom.det_mem_minorsIdeal_ideal` and
  `AlgebraicGeometry.Scheme.Modules.Hom.minorsIdeal_le_iff`: the minors lie in the ideal, which is
  contained in another ideal sheaf exactly when they are.
* `AlgebraicGeometry.Scheme.Modules.Hom.minorsIdeal_pullback` and
  `AlgebraicGeometry.Scheme.Modules.Hom.isPullback_rankLocusι`: base change of the ideal of minors
  and of the rank locus.
* `AlgebraicGeometry.Scheme.Modules.Hom.existsUnique_comp_rankLocusι_iff`: the functor of points of
  the rank locus.
* `AlgebraicGeometry.Scheme.Modules.Hom.minorsIdeal_eq_bot_iff_exteriorPower_map_eq_zero`: the
  `p × p` minors of `φ` vanish exactly when `⋀ᵖ φ = 0`. For `p = 1` this says `φ = 0`
  (`AlgebraicGeometry.Scheme.Modules.Hom.minorsIdeal_one_eq_bot_iff`), so the `1 × 1` minors cut out
  the locus where `φ` vanishes
  (`AlgebraicGeometry.Scheme.Modules.Hom.minorsIdeal_one_le_ker_iff`).
* `AlgebraicGeometry.Scheme.Modules.Hom.fittingIdeal_cokernel_eq_minorsIdeal`: comparison with the
  Fitting ideals of the cokernel.
* `AlgebraicGeometry.Scheme.Modules.Hom.mem_support_minorsIdeal_iff`: the points of the closed
  subset cut out by the `p × p` minors, in terms of the rank of `φ` over residue fields.
* `AlgebraicGeometry.Scheme.Modules.Hom.isIso_rankLocusι_of_forall_min_rank_le`: the rank locus is
  all of `X` if `M` is also finite locally free and `r` is at least the smaller of the ranks of `M`
  and `N` at every point.

## References

* J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge Tracts in Mathematics 149,
  Cambridge University Press (2003), §6.1, for the determinantal ideals of a generic matrix.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry LinearMap

universe u

namespace AlgebraicGeometry.Scheme.Modules.Hom

noncomputable section

variable {X : Scheme.{u}} {M N : X.Modules} [M.IsQuasicoherent] (φ : M ⟶ N)
  (hN : isFiniteLocallyFree X N) (p : ℕ)

/-- The ideal sheaf of `p × p` minors of a morphism `φ : M ⟶ N` from a quasi-coherent sheaf to a
finite locally free sheaf. Over an affine open `U` it is generated by the determinants
`det (f j (φ (s i)))` of `p` linear functionals `f j` on `Γ(N, U)` at the images of `p` sections
`s i` of `M`. The index is the size of the minors: `p = 0` gives the unit ideal, and the ideal for
`p = r + 1` cuts out the locus where `φ` has rank at most `r`. -/
def minorsIdeal : X.IdealSheafData where
  ideal U := (range (φ.appₗ U)).minorsIdeal p
  map_ideal_basicOpen U f := by
    have := isQuasicoherent_of_isFiniteLocallyFree N hN
    have := (N.isFiniteLocallyFree_iff_forall_isAffineOpen.1 hN U U.property).2
    have := U.property.isLocalization_basicOpen f
    have := M.isLocalizedModule_basicOpenRestrict U.property f
    have := N.isLocalizedModule_basicOpenRestrict U.property f
    refine ((IsLocalizedModule.isBaseChange (.powers f) Γ(X, X.basicOpen f)
      (N.basicOpenRestrict f)).minorsIdeal_range (IsLocalizedModule.isBaseChange (.powers f)
        Γ(X, X.basicOpen f) (M.basicOpenRestrict f)).span_range_eq_top
      (φ := φ.appₗ U) (ψ := φ.appₗ (X.basicOpen f)) (fun m ↦ ?_) p).symm
    simpa only [appₗ_apply, basicOpenRestrict_apply] using
      φ.naturality_apply (homOfLE (X.basicOpen_le f)) m

/-- Over an affine open `U`, the ideal of `p × p` minors of `φ` is the ideal of minors
(`Submodule.minorsIdeal`) of the image of `Γ(M, U)` in `Γ(N, U)`. -/
@[simp]
theorem minorsIdeal_ideal (U : X.affineOpens) :
    (φ.minorsIdeal hN p).ideal U = (range (φ.appₗ U)).minorsIdeal p :=
  (rfl)

/-- Every `p × p` minor of `φ` over an affine open `U` lies in the ideal of minors. -/
theorem det_mem_minorsIdeal_ideal (U : X.affineOpens) (f : Fin p → Module.Dual Γ(X, U) Γ(N, U))
    (s : Fin p → Γ(M, U)) :
    (Matrix.of fun i j ↦ f j (φ.app U (s i))).det ∈ (φ.minorsIdeal hN p).ideal U := by
  rw [minorsIdeal_ideal]
  exact Submodule.det_mem_minorsIdeal f fun i ↦ ⟨s i, φ.appₗ_apply U _⟩

/-- The ideal of `p × p` minors of `φ` is contained in an ideal sheaf `I` exactly when all
`p × p` minors of `φ` over affine opens lie in `I`. -/
theorem minorsIdeal_le_iff {I : X.IdealSheafData} : φ.minorsIdeal hN p ≤ I ↔
    ∀ (U : X.affineOpens) (f : Fin p → Module.Dual Γ(X, U) Γ(N, U)) (s : Fin p → Γ(M, U)),
      (Matrix.of fun i j ↦ f j (φ.app U (s i))).det ∈ I.ideal U := by
  refine ⟨fun h U f s ↦ h U (φ.det_mem_minorsIdeal_ideal hN p U f s), fun h U ↦ ?_⟩
  rw [minorsIdeal_ideal, Submodule.minorsIdeal_le_iff]
  intro f v hv
  choose s hs using hv
  simpa [← hs] using h U f s

/-- The ideal of `p × p` minors of `φ` is zero exactly when all `p × p` minors of `φ` over affine
opens are zero. -/
theorem minorsIdeal_eq_bot_iff : φ.minorsIdeal hN p = ⊥ ↔
    ∀ (U : X.affineOpens) (f : Fin p → Module.Dual Γ(X, U) Γ(N, U)) (s : Fin p → Γ(M, U)),
      (Matrix.of fun i j ↦ f j (φ.app U (s i))).det = 0 := by
  simp [← le_bot_iff, minorsIdeal_le_iff]

/-- If the sections of `M` and `N` over an affine open `U` have finite bases, the ideal of `p × p`
minors of `φ` over `U` is generated by the `p × p` minors of the matrix of `φ`. -/
theorem minorsIdeal_ideal_eq_span_det {U : X.affineOpens} {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] (b : Module.Basis n Γ(X, U) Γ(M, U)) (c : Module.Basis m Γ(X, U) Γ(N, U)) :
    (φ.minorsIdeal hN p).ideal U = Ideal.span (Set.range fun rc : (Fin p → m) × (Fin p → n) ↦
      ((LinearMap.toMatrix b c (φ.appₗ U)).submatrix rc.1 rc.2).det) := by
  rw [minorsIdeal_ideal, LinearMap.minorsIdeal_range_eq_span_det_toMatrix b c]

/-- The empty determinant is `1`, so the ideal of `0 × 0` minors is the unit ideal. -/
@[simp]
theorem minorsIdeal_zero : φ.minorsIdeal hN 0 = ⊤ := by
  ext U : 2
  simp

/-- Larger minors generate smaller ideals. -/
theorem minorsIdeal_antitone : Antitone (φ.minorsIdeal hN) := fun _ _ h U ↦ by
  rw [minorsIdeal_ideal, minorsIdeal_ideal]
  exact Submodule.minorsIdeal_antitone _ h

/-- The minors of `ψ ≫ φ` lie in the ideal of minors of `φ`. -/
theorem minorsIdeal_comp_le_right {L : X.Modules} [L.IsQuasicoherent] (ψ : L ⟶ M) :
    (ψ ≫ φ).minorsIdeal hN p ≤ φ.minorsIdeal hN p := fun U ↦ by
  rw [minorsIdeal_ideal, minorsIdeal_ideal, appₗ_comp]
  exact Submodule.minorsIdeal_mono (range_comp_le_range _ _) p

/-- The minors of `φ ≫ ψ` lie in the ideal of minors of `φ`. -/
theorem minorsIdeal_comp_le_left {K : X.Modules} (hK : isFiniteLocallyFree X K) (ψ : N ⟶ K) :
    (φ ≫ ψ).minorsIdeal hK p ≤ φ.minorsIdeal hN p := fun U ↦ by
  rw [minorsIdeal_ideal, minorsIdeal_ideal, appₗ_comp, range_comp]
  exact Submodule.minorsIdeal_map_le _ _ _

/-- Morphisms related by a commutative square of isomorphisms have the same ideals of minors. -/
theorem minorsIdeal_congr {M' N' : X.Modules} {φ' : M' ⟶ N'} (e : M ≅ M') (e' : N ≅ N')
    (h : φ ≫ e'.hom = e.hom ≫ φ') :
    haveI : M'.IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e inferInstance
    φ.minorsIdeal hN p = φ'.minorsIdeal ((isFiniteLocallyFree X).prop_of_iso e' hN) p := by
  have : M'.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e inferInstance
  have hN' : isFiniteLocallyFree X N' := (isFiniteLocallyFree X).prop_of_iso e' hN
  refine le_antisymm ?_ ?_
  · obtain rfl : φ = (e.hom ≫ φ') ≫ e'.inv := by rw [← h, Category.assoc, e'.hom_inv_id,
      Category.comp_id]
    exact (minorsIdeal_comp_le_left _ hN' _ hN _).trans (minorsIdeal_comp_le_right _ hN' _ _)
  · obtain rfl : φ' = (e.inv ≫ φ) ≫ e'.hom := by rw [Category.assoc, h, e.inv_hom_id_assoc]
    exact (minorsIdeal_comp_le_left _ hN _ hN' _).trans (minorsIdeal_comp_le_right _ hN _ _)

/-- **Base change.** The ideal of minors of the pullback of `φ` along any morphism `g` is the
inverse image of the ideal of minors of `φ`. -/
@[simp] -- To apply this lemma, `simp` needs a proof of `hN`, as in `simp [hN]`.
theorem minorsIdeal_pullback {T : Scheme.{u}} (g : T ⟶ X) :
    ((pullback g).map φ).minorsIdeal (isFiniteLocallyFree_pullback g hN) p =
      (φ.minorsIdeal hN p).comap g := by
  have := isQuasicoherent_of_isFiniteLocallyFree N hN
  refine IdealSheafData.ext_of_comap_fromSpec_over g fun U V hVU ↦ ?_
  have := (N.isFiniteLocallyFree_iff_forall_isAffineOpen.1 hN U U.property).2
  let := (g.appLE U V hVU).hom.toAlgebra
  let := Module.compHom Γ((pullback g).obj M, V) (g.appLE U V hVU).hom
  let := Module.compHom Γ((pullback g).obj N, V) (g.appLE U V hVU).hom
  have := IsScalarTower.of_compHom Γ(X, U) Γ(T, V) Γ((pullback g).obj M, V)
  have := IsScalarTower.of_compHom Γ(X, U) Γ(T, V) Γ((pullback g).obj N, V)
  rw [IdealSheafData.comap_fromSpec_eq_ofIdealTop _ V.property,
    IdealSheafData.comap_comap_fromSpec_eq_ofIdealTop _ g U.property V.property hVU,
    minorsIdeal_ideal, minorsIdeal_ideal,
    (g.isBaseChange_pullbackSectionsLE_appLE N U.property V.property hVU).minorsIdeal_range
      (g.isBaseChange_pullbackSectionsLE_appLE M U.property V.property hVU).span_range_eq_top
      (φ := φ.appₗ U) (fun s ↦ ?_) p, RingHom.algebraMap_toAlgebra]
  simpa using g.pullbackSectionsLE_naturality M U V hVU φ s

/-- The ideal of `p × p` minors of `φ` is zero exactly when the exterior power `⋀ᵖ φ` is zero. -/
theorem minorsIdeal_eq_bot_iff_exteriorPower_map_eq_zero :
    φ.minorsIdeal hN p = ⊥ ↔ (exteriorPower p).map φ = 0 := by
  have := isQuasicoherent_of_isFiniteLocallyFree N hN
  have key (U : X.affineOpens) :
      (φ.minorsIdeal hN p).ideal U = ⊥ ↔ ((exteriorPower p).map φ).appₗ U = 0 := by
    have := (N.isFiniteLocallyFree_iff_forall_isAffineOpen.1 hN U U.property).2
    -- Over the affine open `U`, `⋀ᵖ φ` is the exterior power of the map `φ` on sections.
    have h := M.appₗ_exteriorPower_map_comp φ U.property p
    rw [minorsIdeal_ideal, minorsIdeal_range_eq_bot_iff_exteriorPower_map_eq_zero]
    exact ⟨fun h₀ ↦ (LinearEquiv.eq_comp_toLinearMap_iff _ 0).1 (h.trans (by simp [h₀])),
      fun h₀ ↦ (LinearEquiv.comp_toLinearMap_eq_iff _ 0).1 (h.symm.trans (by simp [h₀]))⟩
  refine ⟨fun h ↦ hom_ext_of_isAffineOpen fun U hU ↦ ?_, fun h ↦ ?_⟩
  · ext s
    simpa using congr($((key ⟨U, hU⟩).1 (by simp [h])) s)
  · refine IdealSheafData.ext (funext fun U ↦ (key U).2 ?_)
    ext s
    simp [h]

/-- The ideal of `1 × 1` minors of `φ` is zero exactly when `φ` is zero. -/
@[simp]
theorem minorsIdeal_one_eq_bot_iff : φ.minorsIdeal hN 1 = ⊥ ↔ φ = 0 := by
  -- The natural isomorphism `⋀¹ ≅ 𝟭` identifies `⋀¹ φ` with `φ`.
  let e : exteriorPower (X := X) 1 ≅ 𝟭 _ := SheafOfModules.exteriorPowerOneIso X.sheaf
  rw [minorsIdeal_eq_bot_iff_exteriorPower_map_eq_zero, ← NatIso.naturality_2 e φ,
    comp_eq_zero_iff_of_epi, comp_eq_zero_iff_of_mono, Functor.id_map]

/-- The ideal of `1 × 1` minors of `φ` cuts out the locus where `φ` vanishes: it lies in the kernel
of a morphism `g : T ⟶ X` exactly when `g^* φ` is zero. -/
theorem minorsIdeal_one_le_ker_iff {T : Scheme.{u}} (g : T ⟶ X) :
    φ.minorsIdeal hN 1 ≤ g.ker ↔ (pullback g).map φ = 0 := by
  rw [IdealSheafData.le_ker_iff_comap_eq_bot, ← minorsIdeal_pullback, minorsIdeal_one_eq_bot_iff]

/-- The zero morphism has no nonzero minors of positive size. -/
@[simp]
theorem minorsIdeal_zero_hom_succ : (0 : M ⟶ N).minorsIdeal hN (p + 1) = ⊥ :=
  le_bot_iff.1 <| (minorsIdeal_antitone 0 hN (Nat.le_add_left 1 p)).trans <| le_of_eq <|
    (minorsIdeal_one_eq_bot_iff 0 hN).2 rfl

/-- A point `x` lies in the closed subset cut out by the `p × p` minors of `φ` exactly when `φ` has
rank less than `p` on the fibres over the residue field of `x`. -/
theorem mem_support_minorsIdeal_iff {x : X} {U : X.affineOpens} (hx : x ∈ U.val) :
    x ∈ (φ.minorsIdeal hN p).support ↔
      letI := (X.evaluation U x hx).hom.toAlgebra
      Module.finrank (X.residueField x)
        (range ((φ.appₗ U).baseChange (X.residueField x))) < p := by
  let := (X.evaluation U x hx).hom.toAlgebra
  have := isQuasicoherent_of_isFiniteLocallyFree N hN
  obtain ⟨_, _⟩ := N.isFiniteLocallyFree_iff_forall_isAffineOpen.1 hN U U.property
  have h := (TensorProduct.isBaseChange Γ(X, U) Γ(N, U) (X.residueField x)).minorsIdeal_range
    (TensorProduct.isBaseChange Γ(X, U) Γ(M, U) (X.residueField x)).span_range_eq_top
    (φ := φ.appₗ U) (ψ := (φ.appₗ U).baseChange (X.residueField x)) (fun _ ↦ by simp) p
  rw [← Submodule.minorsIdeal_eq_bot_iff_finrank_lt, h,
    IdealSheafData.mem_support_iff_of_mem hx, minorsIdeal_ideal, Ideal.map_eq_bot_iff_le_ker,
    Scheme.mem_zeroLocus_iff]
  simp [IsMemLE.le_iff_mem_imp_mem, RingHom.algebraMap_toAlgebra]

/-- If near every point the image of `φ` lies in a subsheaf generated by fewer than `p` sections
of `N`, then the ideal of `p × p` minors of `φ` is zero. -/
theorem minorsIdeal_eq_bot_of_forall_exists_range_le_span
    (h : ∀ x : X, ∃ (U : X.affineOpens) (n : ℕ) (t : Fin n → Γ(N, U)), x ∈ U.val ∧ n < p ∧
      range (φ.appₗ U) ≤ Submodule.span Γ(X, U) (Set.range t)) :
    φ.minorsIdeal hN p = ⊥ := by
  choose U n t hx hn ht using h
  refine IdealSheafData.ext_of_iSup_eq_top U
    ((TopologicalSpace.Opens.iSup_eq_top_iff_forall_exists_mem _).2 fun x ↦ ⟨x, hx x⟩) fun x ↦ ?_
  rw [minorsIdeal_ideal, Submodule.minorsIdeal_eq_bot_of_le_span_range (ht x) (by simpa using hn x),
    IdealSheafData.ideal_bot, Pi.bot_apply]

omit [M.IsQuasicoherent] in
/-- Near a point where the finite locally free sheaf `N` has rank less than `p`, the image of `φ`
lies in the span of fewer than `p` sections of `N`. -/
private theorem exists_range_le_span_of_rank_lt {x : X}
    (hx : FiniteLocallyFreeSheaf.rank ⟨N, hN⟩ x < p) :
    ∃ (U : X.affineOpens) (n : ℕ) (t : Fin n → Γ(N, U)), x ∈ U.val ∧ n < p ∧
      range (φ.appₗ U) ≤ Submodule.span Γ(X, U) (Set.range t) := by
  obtain ⟨U, hU, hxU, -, ⟨b⟩⟩ := FiniteLocallyFreeSheaf.exists_isAffineOpen_basis_sections
    ⟨N, hN⟩ (TopologicalSpace.Opens.mem_top x)
  exact ⟨⟨U, hU⟩, _, b, hxU, hx, b.span_eq ▸ le_top⟩

/-- A morphism to a finite locally free sheaf has no nonzero minors of size greater than the rank of
the target at every point. The source need not be locally free. -/
theorem minorsIdeal_eq_bot_of_forall_rank_lt
    (h : ∀ x, FiniteLocallyFreeSheaf.rank ⟨N, hN⟩ x < p) : φ.minorsIdeal hN p = ⊥ :=
  φ.minorsIdeal_eq_bot_of_forall_exists_range_le_span hN p fun x ↦
    φ.exists_range_le_span_of_rank_lt hN p (h x)

omit [M.IsQuasicoherent] in
/-- A morphism of finite locally free sheaves has no nonzero minors of size greater than the
smaller of the two ranks at every point. -/
theorem minorsIdeal_eq_bot_of_forall_min_rank_lt (hM : isFiniteLocallyFree X M)
    (h : ∀ x, min (FiniteLocallyFreeSheaf.rank ⟨M, hM⟩ x)
      (FiniteLocallyFreeSheaf.rank ⟨N, hN⟩ x) < p) :
    haveI : M.IsQuasicoherent := isQuasicoherent_of_isFiniteLocallyFree M hM
    φ.minorsIdeal hN p = ⊥ := by
  have : M.IsQuasicoherent := isQuasicoherent_of_isFiniteLocallyFree M hM
  refine φ.minorsIdeal_eq_bot_of_forall_exists_range_le_span hN p fun x ↦ ?_
  rcases min_lt_iff.1 (h x) with hx | hx
  · obtain ⟨U, hU, hxU, -, ⟨b⟩⟩ := FiniteLocallyFreeSheaf.exists_isAffineOpen_basis_sections
      ⟨M, hM⟩ (TopologicalSpace.Opens.mem_top x)
    refine ⟨⟨U, hU⟩, _, φ.appₗ U ∘ b, hxU, hx, ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, range_eq_map]
  · exact φ.exists_range_le_span_of_rank_lt hN p hx

/-- **Minors and Fitting ideals.** If `N` has constant rank `n`, the Fitting ideals of the cokernel
of `φ` are the ideals of minors of `φ`: `Fitt_k(coker φ)` is the ideal of minors of size `n - k`,
which is the unit ideal for `k ≥ n`. The cokernel is quasi-coherent because `M` and `N` are, and of
finite type because `N` is, so its Fitting ideals are defined. -/
theorem fittingIdeal_cokernel_eq_minorsIdeal {n : ℕ}
    (hn : ∀ x, FiniteLocallyFreeSheaf.rank ⟨N, hN⟩ x = n) (k : ℕ) :
    haveI : N.IsQuasicoherent := isQuasicoherent_of_isFiniteLocallyFree N hN
    haveI : N.IsFinitePresentation := hN.2
    (cokernel φ).fittingIdeal (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) k =
      φ.minorsIdeal hN (n - k) := by
  have : N.IsQuasicoherent := isQuasicoherent_of_isFiniteLocallyFree N hN
  have : N.IsFinitePresentation := hN.2
  choose U hU hxU _ b using fun x : X ↦ FiniteLocallyFreeSheaf.exists_isAffineOpen_basis_sections
    ⟨N, hN⟩ (TopologicalSpace.Opens.mem_top x)
  refine IdealSheafData.ext_of_iSup_eq_top (fun x ↦ ⟨U x, hU x⟩)
    ((TopologicalSpace.Opens.iSup_eq_top_iff_forall_exists_mem _).2 fun x ↦ ⟨x, hxU x⟩) fun x ↦ ?_
  obtain ⟨b⟩ := b x
  have := (cokernel φ).finite_sections_of_isAffineOpen (U x) (hU x)
  have : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  -- Over `U x`, the sections of `N` map onto those of the cokernel, with kernel the image of `φ`.
  have hsurj := (cokernel.π φ).appₗ_surjective_of_epi_of_isAffineOpen (U x) (hU x)
  have hker : ker ((cokernel.π φ).appₗ (U x)) = range (φ.appₗ (U x)) := by
    ext s
    have hS := ShortComplex.cokernelSequence_exact φ
    dsimp only [ShortComplex.cokernelSequence] at hS
    simpa using exact_app_of_isAffineOpen hS (U x) (hU x) s
  rw [fittingIdeal_ideal, minorsIdeal_ideal, TauCeti.fittingIdeal_eq_minorsIdeal_ker hsurj, hker,
    Module.finrank_eq_card_basis b, Fintype.card_fin, hn]

/-- The **rank locus** of `φ`: the closed subscheme of `X` where `φ` has rank at most `r`, cut out
by the `(r + 1) × (r + 1)` minors of `φ`. -/
abbrev rankLocus (r : ℕ) : Scheme.{u} := (φ.minorsIdeal hN (r + 1)).subscheme

/-- The inclusion of the rank locus of `φ` into `X`. -/
abbrev rankLocusι (r : ℕ) : φ.rankLocus hN r ⟶ X := (φ.minorsIdeal hN (r + 1)).subschemeι

variable {T : Scheme.{u}} (g : T ⟶ X)

/-- **The functor of points of the rank locus.** A morphism `g : T ⟶ X` factors, necessarily
uniquely, through the locus where `φ` has rank at most `r` exactly when the ideal of
`(r + 1) × (r + 1)` minors of `g^* φ` is zero. -/
theorem existsUnique_comp_rankLocusι_iff (r : ℕ) :
    (∃! h : T ⟶ φ.rankLocus hN r, h ≫ φ.rankLocusι hN r = g) ↔
      ((pullback g).map φ).minorsIdeal (isFiniteLocallyFree_pullback g hN) (r + 1) = ⊥ := by
  rw [IdealSheafData.existsUnique_lift_iff_le_ker, IdealSheafData.le_ker_iff_comap_eq_bot,
    minorsIdeal_pullback]

/-- A morphism `g : T ⟶ X` factors through the locus where `φ` has rank at most `r` exactly when
every `(r + 1) × (r + 1)` minor of `g^* φ` over an affine open of `T` is zero as a function. -/
theorem existsUnique_comp_rankLocusι_iff_forall_det_eq_zero (r : ℕ) :
    (∃! h : T ⟶ φ.rankLocus hN r, h ≫ φ.rankLocusι hN r = g) ↔
      ∀ (V : T.affineOpens) (f : Fin (r + 1) → Module.Dual Γ(T, V) Γ((pullback g).obj N, V))
        (s : Fin (r + 1) → Γ((pullback g).obj M, V)),
        (Matrix.of fun i j ↦ f j (((pullback g).map φ).app V (s i))).det = 0 := by
  rw [existsUnique_comp_rankLocusι_iff, minorsIdeal_eq_bot_iff]

/-- The minors of `φ` pull back into the ideal of minors of `g^* φ`. -/
theorem minorsIdeal_le_map_minorsIdeal_pullback : φ.minorsIdeal hN p ≤
    (((pullback g).map φ).minorsIdeal (isFiniteLocallyFree_pullback g hN) p).map g :=
  IdealSheafData.le_map_iff_comap_le.2 (φ.minorsIdeal_pullback hN p g).ge

/-- A morphism `g : T ⟶ X` factors through the locus where `φ` has rank at most `r` exactly when
the `(r + 1)`-st exterior power of `g^* φ` is zero. -/
theorem existsUnique_comp_rankLocusι_iff_exteriorPower_map_eq_zero (r : ℕ) :
    (∃! h : T ⟶ φ.rankLocus hN r, h ≫ φ.rankLocusι hN r = g) ↔
      (exteriorPower (r + 1)).map ((pullback g).map φ) = 0 := by
  rw [existsUnique_comp_rankLocusι_iff, minorsIdeal_eq_bot_iff_exteriorPower_map_eq_zero]

/-- **Base change of the rank locus.** The rank locus of `g^* φ` is the fibre product of `g` with
the rank locus of `φ`. -/
theorem isPullback_rankLocusι (r : ℕ) :
    IsPullback (((pullback g).map φ).rankLocusι (isFiniteLocallyFree_pullback g hN) r)
      (IdealSheafData.subschemeMap _ _ g (φ.minorsIdeal_le_map_minorsIdeal_pullback hN (r + 1) g))
      g (φ.rankLocusι hN r) := by
  simpa using (IdealSheafData.isPullback_subschemeMap_of_eq (φ.minorsIdeal_pullback hN _ g)
    (IsPullback.of_id_snd (f := g))).flip

omit [M.IsQuasicoherent] in
/-- If at every point the smaller of the ranks of `M` and `N` is at most `r`, then the locus where
`φ` has rank at most `r` is all of `X`. -/
theorem isIso_rankLocusι_of_forall_min_rank_le (hM : isFiniteLocallyFree X M) {r : ℕ}
    (h : ∀ x, min (FiniteLocallyFreeSheaf.rank ⟨M, hM⟩ x)
      (FiniteLocallyFreeSheaf.rank ⟨N, hN⟩ x) ≤ r) :
    haveI : M.IsQuasicoherent := isQuasicoherent_of_isFiniteLocallyFree M hM
    IsIso (φ.rankLocusι hN r) :=
  haveI : M.IsQuasicoherent := isQuasicoherent_of_isFiniteLocallyFree M hM
  (isIso_subschemeι_iff_eq_bot _).2 <|
    φ.minorsIdeal_eq_bot_of_forall_min_rank_lt hN _ hM fun x ↦ Nat.lt_succ_of_le (h x)

end

end AlgebraicGeometry.Scheme.Modules.Hom
