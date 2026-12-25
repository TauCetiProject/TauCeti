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
import TauCeti.AlgebraicGeometry.Normalization.Proper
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
bundle, `b` is relatively ample for `q : Q ⟶ S` as soon as the projective bundle is quasi-compact
over `S`, in particular when `f_* L` is of finite type. The morphism `q` is separated, and it is
universally closed when `f` is. In this generality `c` need not be a contraction.

When `f` is proper, so is `φ`, the factorization is the Stein factorization of `φ`, with
`Q = Spec (φ_* 𝒪_X)`, and `c` is a contraction, the *contraction* of `L`: it is proper and
`c_* 𝒪_X = 𝒪_Q` (`AlgebraicGeometry.Scheme.Hom.isContraction_toNormalization`). When moreover `S`
is locally Noetherian, `f_* L` is coherent, `Q` is finite over the projective bundle
(`AlgebraicGeometry.Scheme.Hom.isFinite_fromNormalization_of_isProper`) and `q` is proper. The
locally Noetherian hypothesis thus gives that `q` is of finite type, and also that `f_* L` is of
finite type, so that `b` is relatively ample. The criterion on the fibres below assumes it as well.

For a class `a` relatively globally generated for a proper morphism to a locally Noetherian scheme,
the construction thus gives a contraction `c` over `S` to a scheme proper over `S` and a relatively
ample class `b` with `c^* b = a`. If `a` is only relatively semiample, this applies to a relatively
globally generated power `aⁿ` with `n > 0`. Conversely, over a quasi-compact base such a
factorization for a positive power of `a` forces `a` to be relatively semiample.

When `f` is proper and flat and `S` is locally Noetherian, `L` is relatively globally generated as
soon as its restriction to every fibre of `f` is globally generated and has vanishing `H¹`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.isRelativelyGloballyGenerated_of_fiber`), so the
contraction then exists under hypotheses on `L` along the fibres alone.

When `b` is relatively ample, it is ample on the fibres of `q`; since `c^* b = L`, the morphism `c`
is then constant on an integral proper curve in a fibre of `f` exactly when `L` has degree zero on
it. Two contractions of `X` over `S`, with targets quasi-compact, separated and locally of finite
type over `S`, are isomorphic under `X` and over `S` as soon as each of them maps every integral
curve in a fibre of the other over a closed point of its target to a single point
(`AlgebraicGeometry.Scheme.Hom.exists_iso_of_isContraction`).

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.contraction`, `toContraction`, `contractionToBase`
  and `contractionClass`: the relative normalization `Q`, the morphisms `c : X ⟶ Q` and
  `q : Q ⟶ S` and the class `b`, for `f` quasi-compact and quasi-separated.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.toContraction_fromNormalization`: `c` followed by the
  integral morphism `Q ⟶ P_S(f_* L)` is `φ`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_toContraction_contractionClass`:
  `c^* b = L`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isRelativelyAmple_contractionClass`: `b` is
  relatively ample for `q` when `P_S(f_* L)` is quasi-compact over `S`.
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
  is the relative homogeneous spectrum of the sections of the powers of one invertible sheaf. Here
  the contraction is the Stein factorization of the morphism given by one generated power, which
  needs no statement on the algebra of sections.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik 48, Springer,
  2004, Theorem 2.1.27 (semiample fibrations) and its proof. There `X` is a normal
  projective variety over a field and the contraction is that of all sufficiently divisible
  powers at once; here the base is a locally Noetherian scheme, `X` is any scheme proper over it,
  and the contraction of one generated power is constructed, by the same Stein factorization.
* The Stacks Project, Tag 03H0, for the Stein factorization.
-/

public section

open CategoryTheory AlgebraicGeometry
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

/-- The canonical morphism `c : X ⟶ Q` to the relative normalization, for a relatively globally
generated invertible sheaf `L`: the first part of the factorization through `Q` of the morphism
`X ⟶ P_S(f_* L)` defined by the sections of `L`. When `f` is proper, `c` is a contraction, the
**contraction** of `L` (`isContraction_toContraction`). -/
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

/-- The scheme `Q` is the relative normalization of the projective bundle in `X`, along the
morphism defined by the sections of `L`. -/
theorem contraction_def :
    L.contraction f hL = (L.relativeProjectiveMap f hL).normalization :=
  (rfl)

/-- The morphism `c : X ⟶ Q` is the canonical morphism to the relative normalization, along the
morphism defined by the sections of `L`. -/
theorem toContraction_def :
    L.toContraction f hL = (L.relativeProjectiveMap f hL).toNormalization :=
  (rfl)

/-- The structure morphism `q : Q ⟶ S` is the morphism from the relative normalization to the
projective bundle followed by the projection. -/
theorem contractionToBase_def :
    L.contractionToBase f hL = (L.relativeProjectiveMap f hL).fromNormalization ≫
      projectiveBundle.projection S ((pushforward f).obj L.obj) :=
  (rfl)

/-- The class `b` on `Q` is the pullback of the class of `𝒪(1)` on the projective bundle. -/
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

/-- **The class `b` is relatively ample.** If the projective bundle `P_S(f_* L)` is quasi-compact
over `S`, for instance if `f_* L` is of finite type, the class `b` on the relative normalization
`Q` is relatively ample for `q : Q ⟶ S`: it is pulled back from `𝒪(1)` along the integral morphism
from `Q` to `P_S(f_* L)`. -/
theorem isRelativelyAmple_contractionClass
    [QuasiCompact (projectiveBundle.projection S ((pushforward f).obj L.obj))] :
    (L.contractionClass f hL).IsRelativelyAmple (L.contractionToBase f hL) := by
  rw [contractionClass_def, contractionToBase_def]
  exact (projectiveBundle.isRelativelyAmple_twistingSheaf S _ one_pos).pullback
    (L.relativeProjectiveMap f hL).fromNormalization

/-- The scheme `Q` is separated over `S`. -/
instance isSeparated_contractionToBase : IsSeparated (L.contractionToBase f hL) := by
  rw [contractionToBase_def]
  infer_instance

end QuasiCompactQuasiSeparated

/-- The scheme `Q` is universally closed over `S` when `f` is universally closed and
quasi-separated, because `c : X ⟶ Q` is then surjective. -/
instance universallyClosed_contractionToBase [UniversallyClosed f] [QuasiSeparated f]
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) :
    UniversallyClosed (L.contractionToBase f hL) :=
  have : Surjective (L.toContraction f hL) := by
    rw [toContraction_def]
    infer_instance
  have : UniversallyClosed (L.toContraction f hL ≫ L.contractionToBase f hL) := by
    rwa [toContraction_contractionToBase]
  .of_comp_surjective (L.toContraction f hL) _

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
  have := f.isFinitePresentation_pushforward_of_isProper L.obj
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
