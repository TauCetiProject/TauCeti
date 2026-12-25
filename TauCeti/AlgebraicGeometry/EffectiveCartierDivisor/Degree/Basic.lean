/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Functor.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section

/-!
# Relative effective Cartier divisors of fixed degree

Let `f : X ⟶ S` be a proper family of curves. A relative effective Cartier divisor `D` on
`X_T = T ×_S X` is finite flat over `T`, so its degree at `t : T` is the rank of its closed
subscheme over `t`. The degree is preserved by arbitrary base change. Consequently, the divisors
whose degree is everywhere a fixed natural number `d` form a subfunctor `Div^d_{X/S}` of the
functor of relative effective Cartier divisors.

This fixed-degree functor is the functor represented by the symmetric power `Symᵈ X` when `f` is
a smooth proper curve. This file constructs the functor; it does not prove representability.

## Main declarations

* `TauCeti.AlgebraicGeometry.relativeEffectiveCartierDegreeSubfunctor`: the subfunctor
  `Div^d_{X/S}` of relative effective Cartier divisors of degree `d`;
* `TauCeti.AlgebraicGeometry.nonempty_relativeEffectiveCartierDegreeSubfunctor_obj_id_iff`:
  over a field, rational divisors of degree `d` are effective Cartier divisors on `X` itself;
* `TauCeti.AlgebraicGeometry.relativeEffectiveCartierDegreeOneSection`: the degree-one divisor
  supplied by a section of a smooth proper relative curve.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.3.
* The Stacks Project, *Picard Schemes of Curves*, section *Moduli of divisors on smooth curves*.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f]
  [RelativeDimensionLE 1 f]

/-- The subfunctor `Div^d_{X/S}` of relative effective Cartier divisors of degree `d`.

At an `S`-scheme `T`, its elements are relative effective Cartier divisors on
`X_T = T ×_S X` whose finite flat closed subscheme has rank `d` at every point of `T`.
Arbitrary base change preserves this condition. -/
def relativeEffectiveCartierDegreeSubfunctor (d : ℕ) :
    Subfunctor (relativeEffectiveCartierSubfunctor f).toFunctor where
  obj T := {D | (D.val.subschemeι ≫ pullback.fst T.unop.hom f).finrank = fun _ ↦ d}
  map {T T'} φ D hD := by
    have hrel : D.val.IsRelativeEffectiveCartier (pullback.fst T.unop.hom f) :=
      (mem_relativeEffectiveCartierSubfunctor_obj_iff (f := f)).mp D.property
    have : Flat (D.val.subschemeι ≫ pullback.fst T.unop.hom f) := hrel.flat
    have : IsFinite (D.val.subschemeι ≫ pullback.fst T.unop.hom f) := hrel.isFinite
    ext t
    exact (D.val.finrank_comap_of_isPullback _ _ _ _
      (Over.isPullback_pullback_map_left f φ.unop) t).trans
      (congrFun hD (φ.unop.left t))

/-- A relative effective Cartier divisor belongs to `Div^d_{X/S}` exactly when the rank of its
closed subscheme over the base is constantly `d`. -/
@[simp]
lemma mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff
    {d : ℕ} {T : (Over S)ᵒᵖ} {D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj T} :
    D ∈ (relativeEffectiveCartierDegreeSubfunctor f d).obj T ↔
      (D.val.subschemeι ≫ pullback.fst T.unop.hom f).finrank = fun _ ↦ d :=
  Iff.rfl

section Field

variable {k : Type u} [Field k] (f₀ : X ⟶ Spec (.of k))
  [IsProper f₀] [RelativeDimensionLE 1 f₀]

/-- Over a field, a rational point of the degree-`d` divisor functor exists exactly when
there is an effective Cartier divisor of degree `d` on `X` itself. -/
theorem nonempty_relativeEffectiveCartierDegreeSubfunctor_obj_id_iff {d : ℕ} :
    ((relativeEffectiveCartierDegreeSubfunctor f₀ d).obj
      (Opposite.op (Over.mk (𝟙 _)))).Nonempty ↔
      ∃ I : X.IdealSheafData, I.IsEffectiveCartier ∧
        (I.subschemeι ≫ f₀).finrank default = d := by
  let p := pullback.fst (𝟙 (Spec (.of k))) f₀
  let q := pullback.snd (𝟙 (Spec (.of k))) f₀
  have H : IsPullback (inv q) f₀ p (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by
      simp only [q, p, pullback_inv_snd_fst_of_left_isIso, IsIso.inv_id,
        Category.comp_id]⟩
  constructor
  · rintro ⟨⟨I, hI⟩, hd⟩
    have hrel := (mem_relativeEffectiveCartierSubfunctor_obj_iff f₀).1 hI
    have : Flat (I.subschemeι ≫ p) := hrel.flat
    have : IsFinite (I.subschemeι ≫ p) := hrel.isFinite
    refine ⟨I.comap (inv q),
      (Scheme.IdealSheafData.isRelativeEffectiveCartier_iff_isEffectiveCartier _ _).1
        (hrel.comap_of_isPullback H), ?_⟩
    exact (I.finrank_comap_of_isPullback p (inv q) f₀ (𝟙 _) H default).trans
      (congrFun ((mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff f₀).1 hd)
        (default : Spec (.of k)))
  · rintro ⟨I, hI, hd⟩
    have hrel := (Scheme.IdealSheafData.isRelativeEffectiveCartier_iff_isEffectiveCartier
      I f₀).2 hI
    have : Flat (I.subschemeι ≫ f₀) := hrel.flat
    have : IsFinite (I.subschemeι ≫ f₀) := hrel.isFinite
    refine ⟨⟨I.comap q, (mem_relativeEffectiveCartierSubfunctor_obj_iff f₀).2
      (hrel.comap_of_isPullback (IsPullback.of_hasPullback _ _).flip)⟩,
      (mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff f₀).2 ?_⟩
    exact funext fun s : Spec (.of k) ↦ (I.finrank_comap_of_isPullback f₀ q p (𝟙 _)
      (IsPullback.of_hasPullback _ _).flip s).trans
        ((congrArg _ (Subsingleton.elim s default)).trans hd)

end Field

/-- A relative effective Cartier divisor of degree `d` determines an ideal sheaf on the
base-changed source. -/
def relativeEffectiveCartierDegreeIdealInclusion (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor ⟶
      baseChangeIdealSheafFunctor f :=
  (relativeEffectiveCartierDegreeSubfunctor f d).ι ≫ (relativeEffectiveCartierSubfunctor f).ι

/-- Forgetting a relative effective Cartier divisor to its ideal sheaf is monic. -/
instance mono_relativeEffectiveCartierDegreeIdealInclusion (d : ℕ) :
    Mono (relativeEffectiveCartierDegreeIdealInclusion f d) := by
  unfold relativeEffectiveCartierDegreeIdealInclusion
  infer_instance

/-- The inclusion of a Cartier divisor is its underlying ideal sheaf. -/
@[simp↓]
theorem relativeEffectiveCartierDegreeIdealInclusion_app (d : ℕ) (T : (Over S)ᵒᵖ)
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T) :
    (relativeEffectiveCartierDegreeIdealInclusion f d).app T D = D.val.val := (rfl)

variable [SmoothOfRelativeDimension 1 f]

/-- The degree-one relative effective Cartier divisor obtained by pulling a fixed section `x₀`
back to `X_T` for every `S`-scheme `T`. -/
def relativeEffectiveCartierDegreeOneSection (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)
    (T : (Over S)ᵒᵖ) :
    (relativeEffectiveCartierDegreeSubfunctor f 1).toFunctor.obj T :=
  ⟨⟨(baseChangeSection f x₀ hx₀ T.unop).ker,
      (mem_relativeEffectiveCartierSubfunctor_obj_iff (f := f)).mpr
        (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension _
          (baseChangeSection_fst f x₀ hx₀ T.unop))⟩,
    (mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff (f := f)).mpr (by
      have := Scheme.Hom.isClosedImmersion_of_comp_eq_id
        (baseChangeSection f x₀ hx₀ T.unop) (baseChangeSection_fst f x₀ hx₀ T.unop)
      ext t
      simpa using congrFun (Scheme.Hom.finrank_ker_comp_eq_one_of_comp_eq_id
        (baseChangeSection f x₀ hx₀ T.unop) (baseChangeSection_fst f x₀ hx₀ T.unop)) t)⟩

/-- The ideal sheaf underlying the degree-one divisor supplied by a section is the kernel of the
base-changed section. -/
@[simp]
lemma relativeEffectiveCartierDegreeOneSection_val (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)
    (T : (Over S)ᵒᵖ) :
    (relativeEffectiveCartierDegreeOneSection f x₀ hx₀ T).val.val =
      (baseChangeSection f x₀ hx₀ T.unop).ker :=
  (rfl)

/-- Pulling back the degree-one divisor supplied by `x₀` gives the divisor supplied by the
base-changed section. -/
lemma relativeEffectiveCartierDegreeOneSection_map {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) :
    (relativeEffectiveCartierDegreeSubfunctor f 1).toFunctor.map φ
        (relativeEffectiveCartierDegreeOneSection f x₀ hx₀ T) =
      relativeEffectiveCartierDegreeOneSection f x₀ hx₀ T' := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [Subfunctor.toFunctor_map, baseChangeIdealSheafFunctor_map_apply,
    relativeEffectiveCartierDegreeOneSection_val]
  have := Scheme.Hom.isClosedImmersion_of_comp_eq_id
    (baseChangeSection f x₀ hx₀ T.unop) (baseChangeSection_fst f x₀ hx₀ T.unop)
  exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback
    (baseChangeSection f x₀ hx₀ T.unop)
    (by simpa only [baseChangeMap_def] using isPullback_baseChangeSection f x₀ hx₀ φ.unop)).symm

end

end TauCeti.AlgebraicGeometry
