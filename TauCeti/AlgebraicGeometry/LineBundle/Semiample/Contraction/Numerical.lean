/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Trivial
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Contraction
import TauCeti.AlgebraicGeometry.IntersectionNumber.RelativelyAmple
import TauCeti.AlgebraicGeometry.Rigidity.Contraction

/-!
# The curves contracted by the contraction of an invertible sheaf

Let `f : X ⟶ S` be a proper morphism and `L` an invertible sheaf on `X` that is relatively globally
generated for `f`, and let `c : X ⟶ Q` be its contraction
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.toContraction`), which carries a relatively ample class
`b` with `c^* b = L`. This file shows that `c` contracts exactly the curves of `L`-degree zero: a
proper integral curve `C` over `κ(s)` with a morphism to the fibre `X_s` of `f`, for instance a
closed integral curve in `X_s` or its normalization, is mapped by `c` to a single point exactly when
`(L · C) = deg_{κ(s)} (L|_C) = 0`, and otherwise `(L · C) > 0`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.subsingleton_range_toContraction_iff`,
`TauCeti.AlgebraicGeometry.InvertibleSheaf.not_subsingleton_range_toContraction_iff`).

Consequently the contraction of `L` depends only on the numerical class of `L`, up to positive
powers. Let `S` be locally Noetherian and `X` quasi-compact. If `L` and `L'` are relatively
globally generated and have positive powers that are numerically equivalent on the fibres of `f`,
`Lⁿ ≡_f L'ᵐ` with `m, n > 0`, then the contractions of `L` and `L'` are isomorphic under `X` and
over `S`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_iso_contraction_of_relNumericallyTrivial`).
This covers numerically equivalent `L ≡_f L'` (with `m = n = 1`) and the powers `L' = Lⁿ` (with
`m = 1`), so the contraction of a relatively semiample class does not depend on the relatively
globally generated power used to construct it. Conversely, every contraction `c : X ⟶ Q` over `S`,
with `Q` proper over `S` and carrying a relatively ample class `b`, is the contraction of any
relatively globally generated sheaf representing `c^* b`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_iso_contraction_of_isContraction`).

The isomorphisms come from rigidity of contractions
(`AlgebraicGeometry.Scheme.Hom.exists_iso_of_isContraction`): two contractions `c₁ : X ⟶ Q₁` and
`c₂ : X ⟶ Q₂` of a quasi-compact `X`, over `S`, with `Q₁` and `Q₂` locally of finite type over `S`
and carrying relatively ample classes `b₁` and `b₂`, are isomorphic under `X` as soon as `c₁^* b₁`
and `c₂^* b₂` have degree zero on the same proper curves in the fibres of `f`
(`TauCeti.AlgebraicGeometry.LineBundleClass.exists_iso_of_isContraction_of_isRelativelyAmple`). A
curve in the fibre of `c₁` over a closed point `y` of `Q₁` is a proper curve in the fibre of `f`
over the image of `y` in `S` contracted by `c₁`, so `c₁^* b₁` has degree zero on it. Hence so does
`c₂^* b₂`, and since `b₂` is ample on the fibres of `Q₂`, the curve is contracted by `c₂`.

## References

* S. Schröer, *There is no Enriques surface over the integers*, Annals of Mathematics 197 (2023),
  proof of Theorem 1.3, where the morphism defined by a semiample sheaf contracts exactly the
  curves of degree zero and only depends on the numerical class of the sheaf.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik 48, Springer,
  2004, Theorem 2.1.27, for the semiample fibration of a semiample line bundle and the curves it
  contracts.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}}

namespace LineBundleClass

/-- **Contractions carrying relatively ample classes with the same curves of degree zero are
isomorphic.** Let `X` be quasi-compact, `f : X ⟶ S` a morphism, and, for `k = 1, 2`, let
`c_k : X ⟶ Q_k` be a contraction and `q_k : Q_k ⟶ S` a morphism locally of finite type with
`c_k ≫ q_k = f`, and `b_k` a class on `Q_k` relatively ample for `q_k`. If, for every `s` and every
integral curve `C` in the fibre of `f` over `s`, proper over `κ(s)`, the class `c₁^* b₁` has degree
zero on `C` exactly when `c₂^* b₂` does, then the two contractions are isomorphic under `X` and over
`S`. When `f` is proper, all closed integral curves in its fibres are proper. -/
theorem exists_iso_of_isContraction_of_isRelativelyAmple [CompactSpace X] {f : X ⟶ S}
    {Q₁ Q₂ : Scheme.{u}} {c₁ : X ⟶ Q₁} {c₂ : X ⟶ Q₂} [IsContraction c₁] [IsContraction c₂]
    {q₁ : Q₁ ⟶ S} {q₂ : Q₂ ⟶ S} [LocallyOfFiniteType q₁] [LocallyOfFiniteType q₂]
    (h₁ : c₁ ≫ q₁ = f) (h₂ : c₂ ≫ q₂ = f) {b₁ : LineBundleClass Q₁} {b₂ : LineBundleClass Q₂}
    (hb₁ : b₁.IsRelativelyAmple q₁) (hb₂ : b₂.IsRelativelyAmple q₂)
    (H : ∀ (s : S) (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of (S.residueField s)))]
      [IsProper (C ↘ Spec (.of (S.residueField s)))] (i : C ⟶ f.fiber s) [IsClosedImmersion i],
        C ↘ Spec (.of (S.residueField s)) = i ≫ f.fiberToSpecResidueField s →
          topologicalKrullDim C = 1 →
            (intersectionNumber (S.residueField s) i (pullback (f.fiberι s) (pullback c₁ b₁)) = 0 ↔
              intersectionNumber (S.residueField s) i
                (pullback (f.fiberι s) (pullback c₂ b₂)) = 0)) :
    ∃ e : Q₁ ≅ Q₂, c₁ ≫ e.hom = c₂ ∧ e.hom ≫ q₂ = q₁ := by
  have := hb₁.isSeparated
  have := hb₂.isSeparated
  -- The targets are quasi-compact, as images of `X` under surjective morphisms.
  have : CompactSpace Q₁ := c₁.surjective.compactSpace c₁.continuous
  have : CompactSpace Q₂ := c₂.surjective.compactSpace c₂.continuous
  -- Each contraction contracts the curves in the closed fibres of the other.
  refine Scheme.Hom.exists_iso_of_isContraction c₁ c₂ q₁ q₂ (h₁.trans h₂.symm)
    (fun y hy C i _ _ hC ↦ Scheme.Hom.subsingleton_range_comp_of_forall_fiber_comp c₁ q₁ c₂ h₁
      (fun s C _ _ _ i _ hi hC hc ↦ ?_) hy C i hC)
    (fun y hy C i _ _ hC ↦ Scheme.Hom.subsingleton_range_comp_of_forall_fiber_comp c₂ q₂ c₁ h₂
      (fun s C _ _ _ i _ hi hC hc ↦ ?_) hy C i hC)
  · exact (intersectionNumber_pullback_eq_zero_iff_of_isRelativelyAmple h₂ hb₂ i hi hC).mp
      ((H s C i hi hC).mp
        ((intersectionNumber_pullback_eq_zero_iff_of_isRelativelyAmple h₁ hb₁ i hi hC).mpr hc))
  · exact (intersectionNumber_pullback_eq_zero_iff_of_isRelativelyAmple h₁ hb₁ i hi hC).mp
      ((H s C i hi hC).mpr
        ((intersectionNumber_pullback_eq_zero_iff_of_isRelativelyAmple h₂ hb₂ i hi hC).mpr hc))

end LineBundleClass

namespace InvertibleSheaf

variable (L : InvertibleSheaf X) (f : X ⟶ S)

section QuasiCompactQuasiSeparated

variable [QuasiCompact f] [QuasiSeparated f]
  (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f)

/-- **The contraction of `L` contracts exactly the curves of `L`-degree zero.** Let `f : X ⟶ S` be
quasi-compact and quasi-separated and `L` relatively globally generated for `f`, and suppose that
the canonical morphism `Q ⟶ S` of `L` is quasi-compact, for instance when `f` is universally closed
(in particular proper) or `f_* L` is of finite type. Let `C` be a proper integral curve over
`κ(s)` with a morphism `i : C ⟶ X_s` over `κ(s)` to the fibre of `f` over `s`, for instance a
closed integral curve in `X_s` for `f` proper, or the normalization of such a curve. Then `C` is
mapped to a single point by the canonical morphism `c : X ⟶ Q` of `L` (its contraction when `f` is
proper) exactly when `(L · C) = deg_{κ(s)} (L|_C) = 0`. -/
theorem subsingleton_range_toContraction_iff [QuasiCompact (L.contractionToBase f hL)] {s : S}
    {C : Scheme.{u}} [IsIntegral C] [C.Over (Spec (.of (S.residueField s)))]
    [IsProper (C ↘ Spec (.of (S.residueField s)))]
    (i : C ⟶ f.fiber s)
    (hi : C ↘ Spec (.of (S.residueField s)) = i ≫ f.fiberToSpecResidueField s)
    (hC : topologicalKrullDim C = 1) :
    (Set.range (i ≫ f.fiberι s ≫ L.toContraction f hL)).Subsingleton ↔
      LineBundleClass.intersectionNumber (S.residueField s) i
        (LineBundleClass.pullback (f.fiberι s) (LineBundleClass.mk L)) = 0 := by
  rw [← L.pullback_toContraction_contractionClass f hL]
  exact (LineBundleClass.intersectionNumber_pullback_eq_zero_iff_of_isRelativelyAmple
    (L.toContraction_contractionToBase f hL) (L.isRelativelyAmple_contractionClass f hL) i hi
      hC).symm

/-- **`L` is positive on the curves not contracted by its contraction.** Let `f : X ⟶ S` be
quasi-compact and quasi-separated and `L` relatively globally generated for `f`, and suppose that
the canonical morphism `Q ⟶ S` of `L` is quasi-compact, for instance when `f` is universally closed
(in particular proper) or `f_* L` is of finite type. Let `C` be a proper integral curve over
`κ(s)` with a morphism `i : C ⟶ X_s` over `κ(s)` to the fibre of `f` over `s`. Then `C` is not
mapped to a single point by the canonical morphism `c : X ⟶ Q` of `L` (its contraction when `f` is
proper) exactly when `(L · C) = deg_{κ(s)} (L|_C) > 0`. -/
theorem not_subsingleton_range_toContraction_iff [QuasiCompact (L.contractionToBase f hL)] {s : S}
    {C : Scheme.{u}} [IsIntegral C] [C.Over (Spec (.of (S.residueField s)))]
    [IsProper (C ↘ Spec (.of (S.residueField s)))]
    (i : C ⟶ f.fiber s)
    (hi : C ↘ Spec (.of (S.residueField s)) = i ≫ f.fiberToSpecResidueField s)
    (hC : topologicalKrullDim C = 1) :
    ¬ (Set.range (i ≫ f.fiberι s ≫ L.toContraction f hL)).Subsingleton ↔
      0 < LineBundleClass.intersectionNumber (S.residueField s) i
        (LineBundleClass.pullback (f.fiberι s) (LineBundleClass.mk L)) := by
  refine ⟨fun h ↦ ?_, fun h hc ↦
    h.ne' ((L.subsingleton_range_toContraction_iff f hL i hi hC).mp hc)⟩
  rw [← L.pullback_toContraction_contractionClass f hL]
  exact LineBundleClass.intersectionNumber_pullback_pos_of_not_subsingleton_range
    (L.toContraction_contractionToBase f hL) (L.isRelativelyAmple_contractionClass f hL) i hi hC h

end QuasiCompactQuasiSeparated

section Proper

variable [IsProper f] (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f)

/-- **The contraction of an invertible sheaf only depends on its numerical class, up to positive
powers.** Let `f : X ⟶ S` be a proper morphism from a quasi-compact scheme to a locally
Noetherian scheme, and let `L` and `L'` be relatively globally generated for `f`. Suppose that
positive powers `Lⁿ` and `L'ᵐ` are numerically equivalent on the fibres of `f`, that is,
`Lⁿ L'⁻ᵐ ≡_f 0`. Then the contractions of `L` and `L'` are isomorphic under `X` and over `S`. In
particular this holds when `L ≡_f L'`, and when `L'` represents a positive power of `L`. -/
theorem exists_iso_contraction_of_relNumericallyTrivial [IsLocallyNoetherian S] [CompactSpace X]
    {L' : InvertibleSheaf X} (hL' : (LineBundleClass.mk L').IsRelativelyGloballyGenerated f)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : LineBundleClass.RelNumericallyTrivial f
      (LineBundleClass.mk L ^ n * (LineBundleClass.mk L' ^ m)⁻¹)) :
    ∃ e : L.contraction f hL ≅ L'.contraction f hL',
      L.toContraction f hL ≫ e.hom = L'.toContraction f hL' ∧
        e.hom ≫ L'.contractionToBase f hL' = L.contractionToBase f hL := by
  refine LineBundleClass.exists_iso_of_isContraction_of_isRelativelyAmple
    (L.toContraction_contractionToBase f hL) (L'.toContraction_contractionToBase f hL')
    (L.isRelativelyAmple_contractionClass f hL) (L'.isRelativelyAmple_contractionClass f hL')
    fun s C _ _ _ i _ hi hC ↦ ?_
  -- On the curve `C`, `n` times the degree of `L` equals `m` times the degree of `L'`.
  have : RelativeDimensionLE 1 (C ↘ Spec (.of (S.residueField s))) :=
    (relativeDimensionLE_iff_of_field _).mpr hC.le
  have h0 :=
    ((LineBundleClass.relNumericallyTrivial_iff _ _).mp h s).intersectionNumber_eq_zero i hi hC
  simp only [LineBundleClass.intersectionNumber_pullback,
    LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_inv_of_isIntegral,
    LineBundleClass.intersectionNumber_pow_of_isIntegral] at h0
  rw [L.pullback_toContraction_contractionClass f hL,
    L'.pullback_toContraction_contractionClass f hL']
  simp only [LineBundleClass.intersectionNumber_pullback] at h0 ⊢
  rw [← sub_eq_add_neg, sub_eq_zero] at h0
  constructor <;> intro hd
  · simpa [hd, hm.ne'] using h0.symm
  · simpa [hd, hn.ne'] using h0

end Proper

variable [QuasiCompact f] [QuasiSeparated f]
  (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f)

/-- **Every contraction carrying a relatively ample class is the contraction of its pullback.**
Let `f : X ⟶ S` be a morphism from a quasi-compact scheme to a locally Noetherian scheme,
`c : X ⟶ Q` a contraction and `q : Q ⟶ S` a proper morphism with `c ≫ q = f`, and `b` a class on
`Q` relatively ample for `q`. If `L` is relatively globally generated for `f` and represents
`c^* b`, for instance `L = c^* 𝒪(1)` when `Q` is projective over `S`, then the contraction of `L` is
isomorphic to `c` under `X` and over `S`. -/
theorem exists_iso_contraction_of_isContraction [IsLocallyNoetherian S] [CompactSpace X]
    {Q : Scheme.{u}} {c : X ⟶ Q} [IsContraction c] {q : Q ⟶ S} [IsProper q] (hcq : c ≫ q = f)
    {b : LineBundleClass Q} (hb : b.IsRelativelyAmple q)
    (hLb : LineBundleClass.pullback c b = LineBundleClass.mk L) :
    ∃ e : L.contraction f hL ≅ Q, L.toContraction f hL ≫ e.hom = c ∧
      e.hom ≫ q = L.contractionToBase f hL := by
  -- `f = c ≫ q` is proper.
  have : IsProper f := hcq ▸ inferInstance
  exact LineBundleClass.exists_iso_of_isContraction_of_isRelativelyAmple
    (L.toContraction_contractionToBase f hL) hcq (L.isRelativelyAmple_contractionClass f hL) hb
    fun _ _ _ _ _ _ _ _ _ ↦ by rw [L.pullback_toContraction_contractionClass f hL, hLb]

end InvertibleSheaf

end TauCeti.AlgebraicGeometry
