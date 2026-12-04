/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Relatively ample line bundles

Let `f : X ⟶ S` be a morphism of schemes. A line-bundle class `a` on `X` is *relatively ample*
for `f`, or `f`-ample, if for every affine open `V` of `S` its restriction to the open subscheme
`f⁻¹ V` of `X` is ample. This is the positivity notion for families: a prestable family of
marked nodal curves, with its sections disjoint and in the smooth locus, is stable exactly when its
log-dualizing sheaf `ω(Σsᵢ)` is relatively ample; and a relatively ample line bundle gives an open
immersion of `X` into the relative `Proj` over `S` of its section algebra.

Ampleness of the restrictions forces the preimages of affine opens to be quasi-compact and
quasi-separated, so a morphism with a relatively ample line bundle is quasi-compact
(`LineBundleClass.IsRelativelyAmple.quasiCompact`) and quasi-separated
(`LineBundleClass.IsRelativelyAmple.quasiSeparated`). For this reason the quasi-compactness of
`f`, which is part of the usual statement of the definition, is not imposed separately.

The preimage of an affine open under an affine morphism is affine, and every line bundle on an
affine scheme is ample, so every line-bundle class is relatively ample for an affine morphism
(`LineBundleClass.isRelativelyAmple_of_isAffineHom`). The trivial class is relatively ample
exactly when the preimages of affine opens are quasi-affine, that is, when `f` is quasi-affine
(`LineBundleClass.isRelativelyAmple_one_iff`). Over a base with affine diagonal, such as a separated
one, the inclusions of preimages of affine opens are affine morphisms, so an ample class is
relatively ample; over an affine base the two notions agree
(`LineBundleClass.isRelativelyAmple_iff_isAmple`).

## Main definitions

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple f a`: the line-bundle class `a` on
  `X` is relatively ample for `f : X ⟶ S`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.quasiCompact` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.quasiSeparated`: a morphism with a
  relatively ample line bundle is quasi-compact and quasi-separated.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.of_pow`: if a positive power `aⁿ`
  is relatively ample, then so is `a`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_of_isAffineHom`: every line-bundle
  class is relatively ample for an affine morphism.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.isRelativelyAmple`: an ample class is
  relatively ample for every morphism to a scheme with affine diagonal.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_iff_isAmple`: over an affine base,
  relative ampleness is ampleness.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_one_iff`: the trivial class is
  relatively ample exactly when the preimage of every affine open is quasi-affine.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.mul_pullback`: an ample class tensored with
  the pullback of an ample class is ample.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.eventually_isAmple_mul_pullback_pow`:
  if `a` is relatively ample for `f : X ⟶ S` and `b` is ample on `S`, then `a * f^*b ^ n` is
  ample for all sufficiently large `n`.

## References

* The Stacks Project, *Morphisms of Schemes*, Section *Relatively ample sheaves*: the definition
  of a relatively ample invertible sheaf and its first properties.
* A. Grothendieck, *EGA II*, Section 4.6.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {X S : Scheme.{u}}

/-- A line-bundle class `a` on `X` is **relatively ample** for a morphism `f : X ⟶ S`, or
`f`-ample, if for every affine open `V` of `S` the restriction of `a` to the open subscheme `f⁻¹ V`
of `X` is ample. Such an `f` is automatically quasi-compact
(`LineBundleClass.IsRelativelyAmple.quasiCompact`). -/
structure IsRelativelyAmple (f : X ⟶ S) (a : LineBundleClass X) : Prop where
  /-- The restriction of `a` to the preimage of every affine open of the base is ample. -/
  isAmple_pullback (V : S.Opens) (hV : IsAffineOpen V) : (pullback (f ⁻¹ᵁ V).ι a).IsAmple

/-- Relative ampleness is ampleness over every affine open of the base. -/
theorem isRelativelyAmple_iff {f : X ⟶ S} {a : LineBundleClass X} :
    a.IsRelativelyAmple f ↔
      ∀ V : S.Opens, IsAffineOpen V → (pullback (f ⁻¹ᵁ V).ι a).IsAmple :=
  ⟨fun h ↦ h.isAmple_pullback, fun h ↦ ⟨h⟩⟩

/-- A morphism with a relatively ample line-bundle class is quasi-compact: the preimage of every
affine open carries an ample line bundle, so it is quasi-compact. -/
theorem IsRelativelyAmple.quasiCompact {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) : QuasiCompact f :=
  quasiCompact_iff_forall_isAffineOpen.mpr fun V hV ↦
    isCompact_iff_compactSpace.mpr (h.isAmple_pullback V hV).compactSpace

/-- A morphism with a relatively ample line-bundle class is quasi-separated: the preimage of every
affine open carries an ample line bundle, so it is quasi-separated. -/
theorem IsRelativelyAmple.quasiSeparated {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) : QuasiSeparated f :=
  HasAffineProperty.of_iSup_eq_top (fun V : S.affineOpens ↦ V) (iSup_affineOpens_eq_top S)
    fun V ↦ (h.isAmple_pullback V V.property).quasiSeparatedSpace

/-- If a positive power `aⁿ` of a line-bundle class is relatively ample, then so is `a`. -/
theorem IsRelativelyAmple.of_pow {f : X ⟶ S} {a : LineBundleClass X} {n : ℕ} (hn : 0 < n)
    (h : (a ^ n).IsRelativelyAmple f) : a.IsRelativelyAmple f where
  isAmple_pullback V hV := IsAmple.of_pow hn (pullback_pow _ a n ▸ h.isAmple_pullback V hV)

/-- **Every line bundle is relatively ample for an affine morphism.** The preimage of an affine
open under an affine morphism is affine, and every line bundle on an affine scheme is ample. -/
theorem isRelativelyAmple_of_isAffineHom (f : X ⟶ S) [IsAffineHom f] (a : LineBundleClass X) :
    a.IsRelativelyAmple f where
  isAmple_pullback V hV :=
    have : IsAffine (f ⁻¹ᵁ V) := hV.preimage f
    isAmple_of_isAffine _

/-- An ample line-bundle class is relatively ample for every morphism to a base with affine
diagonal, for instance a separated base. -/
theorem IsAmple.isRelativelyAmple
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from S))] {a : LineBundleClass X}
    (h : a.IsAmple) (f : X ⟶ S) : a.IsRelativelyAmple f where
  isAmple_pullback V hV :=
    have : IsAffineHom V.ι := hV.isAffineHom_ι
    have : IsAffineHom (f ⁻¹ᵁ V).ι :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict f V) inferInstance
    h.pullback _

/-- **Over an affine base, relative ampleness is ampleness.** -/
theorem isRelativelyAmple_iff_isAmple [IsAffine S] (f : X ⟶ S) (a : LineBundleClass X) :
    a.IsRelativelyAmple f ↔ a.IsAmple := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isRelativelyAmple f⟩
  have : IsIso (f ⁻¹ᵁ ⊤).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simp)
  exact (isAmple_pullback_iff_of_isIso _ a).mp (h.isAmple_pullback ⊤ (isAffineOpen_top S))

/-- **The structure sheaf is relatively ample exactly for quasi-affine morphisms**: the trivial
class is relatively ample for `f` if and only if the preimage of every affine open of the base is
quasi-affine. -/
@[simp]
theorem isRelativelyAmple_one_iff {f : X ⟶ S} :
    (1 : LineBundleClass X).IsRelativelyAmple f ↔
      ∀ V : S.Opens, IsAffineOpen V → (f ⁻¹ᵁ V).toScheme.IsQuasiAffine := by
  simp only [isRelativelyAmple_iff, pullback_one, isAmple_one_iff]

/-- **An ample class times the pullback of an ample class is ample.** -/
theorem IsAmple.mul_pullback {f : X ⟶ S} {a : LineBundleClass X} {b : LineBundleClass S}
    (ha : a.IsAmple) (hb : b.IsAmple) : (a * LineBundleClass.pullback f b).IsAmple :=
  ha.mul_of_forall_exists_nonvanishingLocus fun x ↦ by
    obtain ⟨m, hm, M, hM, t, hxt, -⟩ := hb.exists_isAffineOpen_nonvanishingLocus (f x)
    refine ⟨m, hm, (InvertibleSheaf.pullback f).obj M,
      by rw [← LineBundleClass.pullback_mk, hM, pullback_pow],
      f.pullbackSectionsLE M.obj ⊤ ⊤ (by simp) t, ?_⟩
    change x ∈ ((Scheme.Modules.pullback f).obj M.obj).nonvanishingLocus
      (f.pullbackSectionsLE M.obj ⊤ ⊤ (by simp) t)
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE f (U := ⊤) (V := ⊤) (by simp) t]
    exact ⟨TopologicalSpace.Opens.mem_top x, hxt⟩

private theorem exists_common_power_section_on_preimage {f : X ⟶ S} (A : InvertibleSheaf X)
    (ha : (mk A).IsRelativelyAmple f) {V : S.Opens} (hV : IsAffineOpen V) :
    ∃ (d : ℕ) (_ : 0 < d) (U : Finset X.Opens),
      (∀ W ∈ U, IsAffineOpen W ∧ W ≤ f ⁻¹ᵁ V) ∧ f ⁻¹ᵁ V ≤ sSup (U : Set X.Opens) ∧
      ∀ P : ℕ, d ∣ P → 0 < P → ∀ W ∈ U,
        ∃ t : Γ(TauCeti.tensorPow A.obj P, f ⁻¹ᵁ V),
          (TauCeti.tensorPow A.obj P).nonvanishingLocus t = W := by
  classical
  obtain ⟨S, hS, hmem⟩ := (ha.isAmple_pullback V hV).exists_finset_isAffineOpen_nonvanishingLocus
  choose haff n hn L₀ hL₀ s₀ hs₀ using fun W : S ↦ hmem W.val W.property
  refine ⟨∏ W : S, n W, Finset.prod_pos fun W _ ↦ hn W, S.image fun W ↦ (f ⁻¹ᵁ V).ι ''ᵁ W,
    fun W hW ↦ ?_, fun x hx ↦ ?_, fun P hdP hP W hW ↦ ?_⟩
  · obtain ⟨W₀, hW₀, rfl⟩ := Finset.mem_image.mp hW
    exact ⟨(haff ⟨W₀, hW₀⟩).image_of_isOpenImmersion (f ⁻¹ᵁ V).ι,
      ((f ⁻¹ᵁ V).ι.image_le_opensRange W₀).trans (Scheme.Opens.opensRange_ι _).le⟩
  · obtain ⟨W₀, hW₀, hxW⟩ := TopologicalSpace.Opens.mem_sSup.mp (hS.symm ▸
      TopologicalSpace.Opens.mem_top (⟨x, hx⟩ : (f ⁻¹ᵁ V).toScheme))
    exact TopologicalSpace.Opens.mem_sSup.mpr
      ⟨_, Finset.mem_image_of_mem _ hW₀, ⟨x, hx⟩, hxW, rfl⟩
  · obtain ⟨W₀, hW₀, rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨q, hq⟩ := (Finset.dvd_prod_of_mem n (Finset.mem_univ ⟨W₀, hW₀⟩)).trans hdP
    have hqpos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ hP.ne' (by simp [hq, hq0])
    let AP : InvertibleSheaf (f ⁻¹ᵁ V).toScheme :=
      ⟨(Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).obj (TauCeti.tensorPow A.obj P),
        (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).prop_of_iso
          ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ V).ι).app
            (TauCeti.tensorPow A.obj P)).symm inferInstance⟩
    have hmk : mk AP = mk (L₀ ⟨W₀, hW₀⟩) ^ q := by
      have hi : mk AP = pullback (f ⁻¹ᵁ V).ι (mk (A.objTensorPow P)) := by
        rw [pullback_mk]
        exact mk_eq_mk_iff.mpr ⟨(Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ V).ι).app
          (TauCeti.tensorPow A.obj P)⟩
      rw [hi, mk_objTensorPow, hq, pow_mul, pullback_pow, pullback_pow, ← hL₀ ⟨W₀, hW₀⟩]
    obtain ⟨r, hr⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow hqpos hmk
      (s₀ ⟨W₀, hW₀⟩)
    let t := ((A.objTensorPow P).obj.restrictAppTopIso (f ⁻¹ᵁ V)).hom r
    refine ⟨t, ?_⟩
    have hrw : r = ((A.objTensorPow P).obj.restrictAppTopIso (f ⁻¹ᵁ V)).inv t :=
      (((A.objTensorPow P).obj.restrictAppTopIso (f ⁻¹ᵁ V)).hom_inv_id_apply r).symm
    have hle := Scheme.Modules.nonvanishingLocus_le (M := TauCeti.tensorPow A.obj P) t
    have hr' := congrArg ((f ⁻¹ᵁ V).ι ''ᵁ ·) (hr.trans (hs₀ ⟨W₀, hW₀⟩))
    rw [hrw, Scheme.Modules.restrictAppTopIso_inv, ConcreteCategory.comp_apply,
      Scheme.Hom.nonvanishingLocus_restrictAppIso_inv, Scheme.Modules.nonvanishingLocus_map,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      Scheme.Opens.ι_image_top, inf_eq_right.mpr hle] at hr'
    simpa [inf_eq_right.mpr hle] using hr'

private theorem nonvanishingLocus_tmulRight_of_map_eq {F N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X F]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {m : ℕ} (hm : 0 < m) (u : Γ(N, ⊤)) (t : Γ(F, N.nonvanishingLocus u))
    (g : Γ(F ⊗ TauCeti.tensorPow N m, ⊤))
    (hg : (F ⊗ TauCeti.tensorPow N m).presheaf.map (homOfLE (N.nonvanishingLocus_le u)).op g =
      Scheme.Modules.tmulRight F (Scheme.Modules.tensorPowSection
        (N.presheaf.map (homOfLE (N.nonvanishingLocus_le u)).op u) m) t) :
    ((F ⊗ TauCeti.tensorPow N m) ⊗ N).nonvanishingLocus (Scheme.Modules.tmulRight _ u g) =
      F.nonvanishingLocus t := by
  rw [Scheme.Modules.nonvanishingLocus_tmulRight, inf_comm,
    ← Scheme.Modules.nonvanishingLocus_map (homOfLE (N.nonvanishingLocus_le u)), hg,
    Scheme.Modules.nonvanishingLocus_tmulRight,
    Scheme.Modules.nonvanishingLocus_tensorPowSection _ hm,
    Scheme.Modules.nonvanishingLocus_map, inf_idem]
  exact inf_eq_left.mpr (F.nonvanishingLocus_le t)

private theorem exists_isAmple_twist_of_openCover [CompactSpace X] [QuasiSeparatedSpace X]
    (A N : InvertibleSheaf X) (P : ℕ) {T : Type*} [Finite T] (u : T → Γ(N.obj, ⊤))
    (U : T → Finset X.Opens)
    (hU : ∀ i W, W ∈ U i → IsAffineOpen W ∧ W ≤ N.obj.nonvanishingLocus (u i))
    (hcov : ∀ x : X, ∃ i, ∃ W ∈ U i, x ∈ W)
    (ht : ∀ p : Σ i, U i,
      ∃ t : Γ(TauCeti.tensorPow A.obj P, N.obj.nonvanishingLocus (u p.1)),
        (TauCeti.tensorPow A.obj P).nonvanishingLocus t = p.2.val) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, 0 < m →
      (mk ((A.objTensorPow P ⊗ N.objTensorPow m) ⊗ N)).IsAmple := by
  classical
  choose t htloc using ht
  have : (TauCeti.tensorPow A.obj P).IsQuasicoherent :=
    InvertibleSheaf.isQuasicoherent_obj (A.objTensorPow P)
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr fun p : Σ i, U i ↦
    Scheme.Modules.eventually_exists_map_eq_tmulRight_tensorPowSection (TauCeti.tensorPow A.obj P)
      (U := ⊤) (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ)
      (u p.1) (t p))
  refine ⟨m₀, fun m hm hmpos ↦ ⟨inferInstance, fun x ↦ ?_⟩⟩
  obtain ⟨i, W, hW, hxW⟩ := hcov x
  obtain ⟨g, hg⟩ := hm₀ m hm ⟨i, W, hW⟩
  let L := (A.objTensorPow P ⊗ N.objTensorPow m) ⊗ N
  let v : Γ(L.obj, ⊤) := Scheme.Modules.tmulRight _ (u i) g
  have hv : L.obj.nonvanishingLocus v = W :=
    (nonvanishingLocus_tmulRight_of_map_eq hmpos (u i) (t ⟨i, W, hW⟩) g hg).trans
      (htloc ⟨i, W, hW⟩)
  exact ⟨1, Nat.one_pos, L, (pow_one _).symm, v, hv ▸ hxW, hv ▸ (hU i W hW).1⟩

private theorem isAmple_mul_pullback_pow_of_le {f : X ⟶ S} {a : LineBundleClass X}
    {b : LineBundleClass S} (hb : b.IsAmple) {n₀ n : ℕ} (hn₀ : (a * pullback f b ^ n₀).IsAmple)
    (hn : n₀ ≤ n) : (a * pullback f b ^ n).IsAmple := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simpa using hn₀
  | succ k ih =>
    simpa [pow_add, pow_one, mul_assoc] using (ih (Nat.le_add_right _ _)).mul_pullback hb

private theorem exists_finite_common_power_cover (B : InvertibleSheaf S)
    (hb : (mk B).IsAmple) :
    ∃ (D : ℕ) (T : Finset S) (s : S → Γ((B.objTensorPow D).obj, ⊤)),
      (∀ i : T, IsAffineOpen ((B.objTensorPow D).obj.nonvanishingLocus (s i))) ∧
        (Set.univ : Set S) ⊆ ⋃ i ∈ T, ((B.objTensorPow D).obj.nonvanishingLocus (s i) : Set S) := by
  have : CompactSpace S := hb.compactSpace
  obtain ⟨D, -, ht⟩ := B.exists_common_power_nonvanishing_cover hb
  choose s hxs hs using ht
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun y : S ↦ ((B.objTensorPow D).obj.nonvanishingLocus (s y) : Set S))
    (fun y ↦ ((B.objTensorPow D).obj.nonvanishingLocus (s y)).isOpen)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hxs y⟩)
  exact ⟨D, T, s, fun i ↦ hs i, hT⟩

/-- **Stacks Tag 01PR**: If `a` is relatively ample for `f : X ⟶ S` and `b` is ample on `S`,
then `a * f^*b ^ n` is ample on `X` for all sufficiently large `n`. -/
@[stacks 01PR]
theorem IsRelativelyAmple.eventually_isAmple_mul_pullback_pow {f : X ⟶ S}
    {a : LineBundleClass X} {b : LineBundleClass S}
    (ha : a.IsRelativelyAmple f) (hb : b.IsAmple) :
    ∀ᶠ n in Filter.atTop, (a * LineBundleClass.pullback f b ^ n).IsAmple := by
  classical
  have : CompactSpace S := hb.compactSpace
  have : QuasiSeparatedSpace S := hb.quasiSeparatedSpace
  have : CompactSpace X := have := ha.quasiCompact; QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := have := ha.quasiSeparated; quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨A, rfl⟩ := LineBundleClass.mk_surjective a
  obtain ⟨B, rfl⟩ := LineBundleClass.mk_surjective b
  obtain ⟨D, T, s, hs, hT⟩ := exists_finite_common_power_cover B hb
  let N := (InvertibleSheaf.pullback f).obj (B.objTensorPow D)
  let u (i : T) : Γ(N.obj, ⊤) := f.pullbackSectionsLE (B.objTensorPow D).obj ⊤ ⊤ (by simp) (s i)
  have hu (i : T) : N.obj.nonvanishingLocus (u i) =
      f ⁻¹ᵁ (B.objTensorPow D).obj.nonvanishingLocus (s i) :=
    (Scheme.Hom.nonvanishingLocus_pullbackSectionsLE f (U := ⊤) (V := ⊤) (by simp)
      (s i)).trans (inf_eq_right.mpr le_top)
  choose d hd U hU hUcov hUsec using fun i : T ↦ exists_common_power_section_on_preimage A ha (hs i)
  let P : ℕ := ∏ i : T, d i
  have hP : 0 < P := Finset.prod_pos fun i _ ↦ hd i
  obtain ⟨m₀, hm₀⟩ := exists_isAmple_twist_of_openCover A N P u U
    (fun i W hW ↦ ⟨(hU i W hW).1, (hu i).symm ▸ (hU i W hW).2⟩)
    (fun x ↦ let ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ (f x)))
      let ⟨W, hW, hxW⟩ := TopologicalSpace.Opens.mem_sSup.mp (hUcov ⟨y, hy⟩ hyx)
      ⟨⟨y, hy⟩, W, hW, hxW⟩)
    (fun p ↦ by
      obtain ⟨t, ht⟩ := hUsec p.1 P (Finset.dvd_prod_of_mem d (Finset.mem_univ p.1)) hP
        p.2.val p.2.property
      refine ⟨(TauCeti.tensorPow A.obj P).presheaf.map (eqToHom (hu p.1)).op t, ?_⟩
      rw [Scheme.Modules.nonvanishingLocus_map, ht, hu, inf_eq_right.mpr (hU p.1 _ p.2.property).2])
  let m : ℕ := P * (m₀ + 2) - 1
  have hPmul : m₀ + 2 ≤ P * (m₀ + 2) := Nat.le_mul_of_pos_left _ hP
  have hLmk : LineBundleClass.mk ((A.objTensorPow P ⊗ N.objTensorPow m) ⊗ N) =
      (LineBundleClass.mk A *
        LineBundleClass.pullback f (LineBundleClass.mk B) ^ (D * (m₀ + 2))) ^ P := by
    simp only [N, mk_tensorObj, mk_objTensorPow, mul_assoc, ← LineBundleClass.pullback_mk]
    rw [← pow_succ, show m + 1 = P * (m₀ + 2) by omega, pullback_pow, ← pow_mul,
      show D * (P * (m₀ + 2)) = D * (m₀ + 2) * P by ring, pow_mul, mul_pow]
  exact Filter.eventually_atTop.mpr ⟨D * (m₀ + 2), fun n hn ↦ isAmple_mul_pullback_pow_of_le hb
    (IsAmple.of_pow hP (hLmk ▸ hm₀ m (by omega) (by omega))) hn⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
