/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Fiber.Relative
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Relative
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple.Contraction
import TauCeti.AlgebraicGeometry.Normalization.Proper
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Immersion
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection

/-!
# The contraction defined by a relatively semiample invertible sheaf

Let `f : X ⟶ S` be a quasi-compact quasi-separated morphism and `L` an invertible sheaf on `X`
that is relatively globally generated for `f`. Its sections define a morphism
`φ : X ⟶ P_S(f_* L)` over `S` with `φ^* 𝒪(1) ≅ L`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.relativeProjectiveMap`). Let

`X ⟶ Q ⟶ P_S(f_* L)`

be the factorization of `φ` through the normalization `Q` of the projective bundle in `X`
(`AlgebraicGeometry.Scheme.Hom.normalization`). Its first part `c : X ⟶ Q` is the canonical
morphism to this relative normalization, a morphism over `S`, and the class `b` on `Q` of the
pullback of `𝒪(1)` satisfies `c^* b = L`. Since `Q` is integral, hence affine, over the projective
bundle, `b` is relatively ample for `q : Q ⟶ S` as soon as `q` is quasi-compact, in particular when
`f` is universally closed or `f_* L` is of finite type. The morphism `q` is separated, and it is
universally closed when `f` is. In this generality `c` need not be a contraction.

When `f` is proper, so is `φ`, the factorization is the Stein factorization of `φ`, with
`Q = Spec (φ_* 𝒪_X)`, and `c` is a contraction, the *contraction* of `L`: it is proper and
`c_* 𝒪_X = 𝒪_Q` (`AlgebraicGeometry.Scheme.Hom.isContraction_toNormalization`). When moreover `S`
is locally Noetherian, `f_* L` is coherent, `Q` is finite over the projective bundle
(`AlgebraicGeometry.Scheme.Hom.isFinite_fromNormalization_of_isProper`) and `q` is proper. For a
relatively semiample class this applies to a relatively globally generated positive power.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.contraction`, `toContraction`, `contractionToBase`
  and `contractionClass`: the relative normalization `Q`, the morphisms `c : X ⟶ Q` and
  `q : Q ⟶ S` and the class `b`, for `f` quasi-compact and quasi-separated.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.toContraction_fromNormalization`: `c` followed by the
  integral morphism `Q ⟶ P_S(f_* L)` is `φ`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_toContraction_contractionClass`:
  `c^* b = L`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isRelativelyAmple_contractionClass`: `b` is
  relatively ample for `q` when `q` is quasi-compact.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isIso_app_toContraction`: `c_* 𝒪_X = 𝒪_Q` when the
  relative projective map of `L` is universally closed, for instance when `f` is.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.existsUnique_iso_contraction`: `c` depends only on the
  ray of the class of `L`. If `M` is relatively globally generated too and `Lᵐ` and `Mⁿ` have the
  same class for some `m, n > 0`, the targets of the canonical morphisms of `L` and `M` are
  isomorphic under `X`, by a unique isomorphism, provided that both morphisms are surjective and
  isomorphisms on functions over every open. Both conditions hold for a sheaf whose relative
  projective map is universally closed. For a power `M = Lⁿ`, take the exponents `n` and `1`.
* `exists_isAffineOpen_preimage_toContraction_eq_nonvanishingLocus`, in the same namespace: `Q` is
  covered by affine opens whose preimages in `X` are nonvanishing loci of sections of `L` over the
  preimages of affine opens of `S`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isContraction_toContraction`: `c` is a contraction
  when `f` is proper.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isProper_contractionToBase`: `q` is proper when `f`
  is proper and `S` is locally Noetherian.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyGloballyGenerated.exists_isContraction`:
  a class relatively globally generated for a proper morphism to a locally Noetherian scheme is
  pulled back, along a contraction, from a relatively ample class on a scheme proper over the base.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_isContraction_of_fiber`: the contraction of
  an invertible sheaf which, on every fibre of a proper flat morphism to a locally Noetherian
  scheme, is globally generated with vanishing `H¹`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelySemiample_iff_exists_isContraction`: over
  a Noetherian base, a class on a scheme proper over it is relatively semiample exactly when a
  positive power of it is pulled back, along a contraction, from a relatively ample class on a
  scheme proper over the base.

## References

* F. Knudsen, *The projectivity of the moduli space of stable curves II: the stacks `M_{g,n}`*,
  Math. Scand. 52 (1983), §1 and Proposition 2.1, p. 174, where the contraction of a pointed curve
  is the relative homogeneous spectrum of the sections of the powers of one invertible sheaf.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik 48, Springer,
  2004, Theorem 2.1.27 (semiample fibrations) and its proof, for a normal projective variety over a
  field; the contraction is constructed here by the same Stein factorization.
* The Stacks Project, Tag 03H0, for the Stein factorization.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.ProjectiveBundles

universe u

namespace TauCeti.AlgebraicGeometry

namespace InvertibleSheaf

noncomputable section

variable {X S : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S)

section QuasiCompactQuasiSeparated

variable [QuasiCompact f] [QuasiSeparated f]
  (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f)

/-- The scheme `Q` attached to a relatively globally generated invertible sheaf `L` on `X` over `S`:
the normalization of the projective bundle `P_S(f_* L)` in `X`, along the morphism defined by the
sections of `L`. When `f` is proper, it is the target of the **contraction** of `L`. -/
abbrev contraction : Scheme.{u} :=
  (L.relativeProjectiveMap f hL).normalization

/-- The canonical morphism `c : X ⟶ Q` to the relative normalization: the first part of the
factorization through `Q` of the morphism `X ⟶ P_S(f_* L)` defined by the sections of `L`. When `f`
is proper, `c` is a contraction, the **contraction** of `L` (`isContraction_toContraction`). -/
def toContraction : X ⟶ L.contraction f hL :=
  (L.relativeProjectiveMap f hL).toNormalization

/-- The structure morphism `q : Q ⟶ S` of the relative normalization `Q`: the integral morphism to
the projective bundle `P_S(f_* L)` followed by the projection. -/
def contractionToBase : L.contraction f hL ⟶ S :=
  (L.relativeProjectiveMap f hL).fromNormalization ≫
    projectiveBundle.projection S ((pushforward f).obj L.obj)

/-- The class `b` on the relative normalization `Q` of the pullback of `𝒪(1)` from the projective
bundle `P_S(f_* L)`. -/
def contractionClass : LineBundleClass (L.contraction f hL) :=
  LineBundleClass.pullback (L.relativeProjectiveMap f hL).fromNormalization
    (LineBundleClass.mk (projectiveBundle.twistingSheaf S ((pushforward f).obj L.obj) 1))

/-- Unfolding lemma for `toContraction`. -/
theorem toContraction_def :
    L.toContraction f hL = (L.relativeProjectiveMap f hL).toNormalization :=
  (rfl)

/-- Unfolding lemma for `contractionToBase`. -/
theorem contractionToBase_def :
    L.contractionToBase f hL = (L.relativeProjectiveMap f hL).fromNormalization ≫
      projectiveBundle.projection S ((pushforward f).obj L.obj) :=
  (rfl)

/-- Unfolding lemma for `contractionClass`. -/
theorem contractionClass_def :
    L.contractionClass f hL =
      LineBundleClass.pullback (L.relativeProjectiveMap f hL).fromNormalization
        (LineBundleClass.mk (projectiveBundle.twistingSheaf S ((pushforward f).obj L.obj) 1)) :=
  (rfl)

/-- The morphism `c : X ⟶ Q` followed by the integral morphism from `Q` to the projective bundle
`P_S(f_* L)` is the morphism `X ⟶ P_S(f_* L)` defined by the sections of `L`. -/
@[reassoc (attr := simp)]
theorem toContraction_fromNormalization :
    L.toContraction f hL ≫ (L.relativeProjectiveMap f hL).fromNormalization =
      L.relativeProjectiveMap f hL := by
  rw [toContraction_def, Scheme.Hom.toNormalization_fromNormalization]

/-- The morphism `c : X ⟶ Q` is a morphism over `S`: `c ≫ q = f`. -/
@[reassoc (attr := simp)]
theorem toContraction_contractionToBase :
    L.toContraction f hL ≫ L.contractionToBase f hL = f := by
  rw [contractionToBase_def, toContraction_fromNormalization_assoc,
    relativeProjectiveMap_projection]

/-- **The class `b` pulls back to `L` along `c : X ⟶ Q`**: `c^* b = L`. -/
@[simp]
theorem pullback_toContraction_contractionClass :
    LineBundleClass.pullback (L.toContraction f hL) (L.contractionClass f hL) =
      LineBundleClass.mk L := by
  rw [contractionClass_def, LineBundleClass.pullback_comp, toContraction_fromNormalization,
    LineBundleClass.pullback_mk]
  exact LineBundleClass.mk_eq_mk_iff.mpr ⟨L.relativeProjectiveMapTwistIso f hL⟩

/-- **The class `b` is relatively ample** for `q : Q ⟶ S` when `q` is quasi-compact, for instance if
`f` is universally closed or `f_* L` is of finite type: it is pulled back from `𝒪(1)` along the
integral morphism from `Q` to `P_S(f_* L)`. -/
theorem isRelativelyAmple_contractionClass [QuasiCompact (L.contractionToBase f hL)] :
    (L.contractionClass f hL).IsRelativelyAmple (L.contractionToBase f hL) := by
  rename_i h
  rw [contractionToBase_def] at h ⊢
  rw [contractionClass_def]
  exact S.isRelativelyAmple_pullback_twistingSheaf _ _ one_pos

/-- **Affine charts of `Q`.** Every point of `Q` has an affine open neighbourhood `D`, lying over an
affine open `W` of `S`, whose preimage under the canonical morphism `c : X ⟶ Q` is the nonvanishing
locus of a section of `L` over `f⁻¹ W`. -/
theorem exists_isAffineOpen_preimage_toContraction_eq_nonvanishingLocus
    (y : L.contraction f hL) :
    ∃ (W : S.Opens) (s : Γ(L.obj, f ⁻¹ᵁ W)) (D : (L.contraction f hL).Opens), IsAffineOpen W ∧
      IsAffineOpen D ∧ D ≤ L.contractionToBase f hL ⁻¹ᵁ W ∧ y ∈ D ∧
        L.toContraction f hL ⁻¹ᵁ D = L.obj.nonvanishingLocus s := by
  let φ := L.relativeProjectiveMap f hL
  let E := (pushforward f).obj L.obj
  obtain ⟨⟨W, e⟩, hy⟩ :=
    (projectiveBundle.isOpenCover_affineBasicOpen S E).exists_mem (φ.fromNormalization y)
  have := L.epi_relativeEvaluation f hL
  refine ⟨W.toOpens, _, φ.fromNormalization ⁻¹ᵁ projectiveBundle.basicOpen S E W.toOpens e,
    W.property, (projectiveBundle.isAffineOpen_basicOpen S E W e).preimage φ.fromNormalization,
    ?_, hy, Eq.trans ?_ (projectiveBundle.classifyingMap_preimage_basicOpen ⟨E, inferInstance⟩ L
      (L.relativeEvaluation f) e)⟩
  · rw [contractionToBase_def, Scheme.Hom.comp_preimage]
    exact φ.fromNormalization.preimage_mono (projectiveBundle.basicOpen_le S E W.toOpens e)
  · rw [← Scheme.Hom.comp_preimage, toContraction_fromNormalization, relativeProjectiveMap_def]

/-- The morphism `c : X ⟶ Q` is quasi-compact. -/
instance quasiCompact_toContraction : QuasiCompact (L.toContraction f hL) := by
  rw [toContraction_def]
  infer_instance

/-- The morphism `c : X ⟶ Q` is quasi-separated. -/
instance quasiSeparated_toContraction : QuasiSeparated (L.toContraction f hL) := by
  rw [toContraction_def]
  infer_instance

/-- The morphism `c : X ⟶ Q` is dominant. -/
instance isDominant_toContraction : IsDominant (L.toContraction f hL) := by
  rw [toContraction_def]
  infer_instance

/-- The scheme `Q` is quasi-compact over `S` when the projective bundle `P_S(f_* L)` is. -/
instance quasiCompact_contractionToBase
    [QuasiCompact (projectiveBundle.projection S ((pushforward f).obj L.obj))] :
    QuasiCompact (L.contractionToBase f hL) := by
  rw [contractionToBase_def]
  infer_instance

/-- The scheme `Q` is separated over `S`. -/
instance isSeparated_contractionToBase : IsSeparated (L.contractionToBase f hL) := by
  rw [contractionToBase_def]
  infer_instance

/-- The morphism `c : X ⟶ Q` is universally closed when the relative projective map of `L` is, for
instance when `f` is universally closed. -/
instance universallyClosed_toContraction [UniversallyClosed (L.relativeProjectiveMap f hL)] :
    UniversallyClosed (L.toContraction f hL) := by
  rw [toContraction_def]
  infer_instance

/-- The scheme `Q` is quasi-compact over `S` when `c : X ⟶ Q` is surjective, for instance when the
relative projective map of `L` is universally closed. -/
instance quasiCompact_contractionToBase_of_surjective [Surjective (L.toContraction f hL)] :
    QuasiCompact (L.contractionToBase f hL) :=
  have : QuasiCompact (L.toContraction f hL ≫ L.contractionToBase f hL) := by
    rwa [toContraction_contractionToBase]
  .of_comp_surjective (L.toContraction f hL) _

/-- The morphism `c : X ⟶ Q` satisfies `c_* 𝒪_X = 𝒪_Q` when the relative projective map of `L` is
universally closed, for instance when `f` is. -/
instance isIso_app_toContraction [UniversallyClosed (L.relativeProjectiveMap f hL)]
    (U : (L.contraction f hL).Opens) : IsIso ((L.toContraction f hL).app U) := by
  rw [toContraction_def]
  exact Scheme.Hom.isIso_app_toNormalization _ U

/-- **The canonical morphism `X ⟶ Q` depends only on the ray of the class.** Let `f : X ⟶ S` be
quasi-compact and quasi-separated, and `L` and `M` invertible sheaves on `X`, relatively globally
generated for `f`. Suppose that the canonical morphisms `c_L : X ⟶ Q_L` and `c_M : X ⟶ Q_M` to the
relative normalizations are surjective and induce isomorphisms on functions over every open, for
instance since `f` is universally closed. If the classes of `Lᵐ` and `Mⁿ` are equal for some
`m, n > 0`, then there is a unique isomorphism `e : Q_L ≅ Q_M` with `c_L ≫ e = c_M`. It is an
isomorphism over `S`, as `c_L` is an epimorphism. -/
theorem existsUnique_iso_contraction [Surjective (L.toContraction f hL)]
    [∀ U, IsIso ((L.toContraction f hL).app U)] (M : InvertibleSheaf X)
    (hM : (LineBundleClass.mk M).IsRelativelyGloballyGenerated f)
    [Surjective (M.toContraction f hM)] [∀ U, IsIso ((M.toContraction f hM).app U)] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (h : LineBundleClass.mk L ^ m = LineBundleClass.mk M ^ n) :
    ∃! e : L.contraction f hL ≅ M.contraction f hM,
      L.toContraction f hL ≫ e.hom = M.toContraction f hM :=
  (L.isRelativelyAmple_contractionClass f hL).existsUnique_iso
    (M.isRelativelyAmple_contractionClass f hM) _ _ inferInstance inferInstance (by simp) hm hn
    (by simpa using h)

end QuasiCompactQuasiSeparated

section UniversallyClosed

variable [UniversallyClosed f] [QuasiSeparated f]
  (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f)

/-- The scheme `Q` is universally closed over `S` when `f` is universally closed and
quasi-separated, because `c : X ⟶ Q` is then surjective. -/
instance universallyClosed_contractionToBase : UniversallyClosed (L.contractionToBase f hL) :=
  have : UniversallyClosed (L.toContraction f hL ≫ L.contractionToBase f hL) := by
    rwa [toContraction_contractionToBase]
  .of_comp_surjective (L.toContraction f hL) _

end UniversallyClosed

section Proper

variable [IsProper f] (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f)

/-- **The morphism `c : X ⟶ Q` is a contraction when `f` is proper**: it is proper and
`c_* 𝒪_X = 𝒪_Q`. -/
instance isContraction_toContraction : IsContraction (L.toContraction f hL) := by
  rw [toContraction_def]
  infer_instance

/-- **The target of the contraction of `L` is proper over a locally Noetherian base.** If `f` is
proper and `S` is locally Noetherian, then `f_* L` is coherent, the projective bundle
`P_S(f_* L)` is proper over `S` and locally Noetherian, and `Q` is finite over it. -/
instance isProper_contractionToBase [IsLocallyNoetherian S] :
    IsProper (L.contractionToBase f hL) := by
  have := f.isFinitePresentation_pushforward_of_isProper L.obj
  rw [contractionToBase_def]
  infer_instance

end Proper

end

end InvertibleSheaf

namespace LineBundleClass

variable {X S : Scheme.{u}} {f : X ⟶ S} {a : LineBundleClass X}

/-- **The contraction of a relatively globally generated class.** Let `f : X ⟶ S` be a proper
morphism to a locally Noetherian scheme and `a` a class on `X` relatively globally generated for
`f`. Then there are a scheme `Q` proper over `S`, a contraction `c : X ⟶ Q` over `S` and a class
`b` on `Q`, relatively ample over `S`, with `c^* b = a`. -/
theorem IsRelativelyGloballyGenerated.exists_isContraction [IsProper f] [IsLocallyNoetherian S]
    (h : a.IsRelativelyGloballyGenerated f) :
    ∃ (Q : Scheme.{u}) (c : X ⟶ Q) (q : Q ⟶ S) (b : LineBundleClass Q),
      c ≫ q = f ∧ IsContraction c ∧ IsProper q ∧ b.IsRelativelyAmple q ∧
        LineBundleClass.pullback c b = a := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  exact ⟨L.contraction f h, L.toContraction f h, L.contractionToBase f h, L.contractionClass f h,
    L.toContraction_contractionToBase f h, inferInstance, inferInstance,
    L.isRelativelyAmple_contractionClass f h, L.pullback_toContraction_contractionClass f h⟩

/-- **The contraction of a relatively semiample class.** Let `f : X ⟶ S` be a proper morphism to
a locally Noetherian scheme and `a` a class on `X` relatively semiample for `f`. Then there are a
scheme `Q` proper over `S`, a contraction `c : X ⟶ Q` over `S` and a class `b` on `Q`, relatively
ample over `S`, whose pullback along `c` is a positive power of `a`. -/
theorem IsRelativelySemiample.exists_isContraction [IsProper f] [IsLocallyNoetherian S]
    (h : a.IsRelativelySemiample f) :
    ∃ (Q : Scheme.{u}) (c : X ⟶ Q) (q : Q ⟶ S) (b : LineBundleClass Q) (n : ℕ),
      0 < n ∧ c ≫ q = f ∧ IsContraction c ∧ IsProper q ∧ b.IsRelativelyAmple q ∧
        LineBundleClass.pullback c b = a ^ n := by
  obtain ⟨n, hn, hgen⟩ := isRelativelySemiample_iff.mp h
  obtain ⟨Q, c, q, b, hb⟩ := hgen.exists_isContraction
  exact ⟨Q, c, q, b, n, hn, hb⟩

/-- **Relatively semiample classes are the classes with a power pulled back from a relatively
ample class along a contraction.** Let `f : X ⟶ S` be a proper morphism to a Noetherian scheme.
A class `a` on `X` is relatively semiample for `f` if and only if there are a scheme `Q` proper
over `S`, a contraction `c : X ⟶ Q` over `S` and a class on `Q`, relatively ample over `S`, whose
pullback along `c` is a positive power of `a`. -/
theorem isRelativelySemiample_iff_exists_isContraction [IsProper f] [IsLocallyNoetherian S]
    [CompactSpace S] :
    a.IsRelativelySemiample f ↔
      ∃ (Q : Scheme.{u}) (c : X ⟶ Q) (q : Q ⟶ S) (b : LineBundleClass Q) (n : ℕ),
        0 < n ∧ c ≫ q = f ∧ IsContraction c ∧ IsProper q ∧ b.IsRelativelyAmple q ∧
          pullback c b = a ^ n :=
  ⟨fun h ↦ h.exists_isContraction, fun ⟨_, _, _, _, _, hn, hf, _, _, hb, h⟩ ↦
    isRelativelySemiample_of_isRelativelyAmple_of_pullback_eq_pow hn hf hb h⟩

end LineBundleClass

open TauCeti.AlgebraicGeometry.Scheme.Modules in
/-- **The contraction of an invertible sheaf generated on the fibres.** Let `f : X ⟶ S` be a
proper flat morphism to a locally Noetherian scheme and `L` an invertible sheaf on `X` such that,
on the fibre `X_s` of `f` at every point `s` of `S`, the restriction `L_s` of `L` is globally
generated and `H¹(X_s, L_s) = 0`. Then there are a scheme `Q` proper over `S`, a contraction
`c : X ⟶ Q` over `S` and a class `b` on `Q`, relatively ample over `S`, with `c^* b = L`. -/
theorem InvertibleSheaf.exists_isContraction_of_fiber {X S : Scheme.{u}} (L : InvertibleSheaf X)
    (f : X ⟶ S) [IsProper f] [Flat f] [IsLocallyNoetherian S]
    (hgen : ∀ s : S, ((pullback (f.fiberι s)).obj L).IsGloballyGenerated)
    (h₁ : ∀ s : S,
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj L.obj) 1)) :
    ∃ (Q : Scheme.{u}) (c : X ⟶ Q) (q : Q ⟶ S) (b : LineBundleClass Q),
      c ≫ q = f ∧ IsContraction c ∧ IsProper q ∧ b.IsRelativelyAmple q ∧
        LineBundleClass.pullback c b = LineBundleClass.mk L :=
  (L.isRelativelyGloballyGenerated_of_fiber f hgen h₁).exists_isContraction

end TauCeti.AlgebraicGeometry
