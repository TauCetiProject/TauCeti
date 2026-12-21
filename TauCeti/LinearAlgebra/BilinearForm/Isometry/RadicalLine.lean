/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Transvection.Basic
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.GroupTheory.GroupExtension.Basic
public import TauCeti.LinearAlgebra.Dual.Line

/-!
# Isometries fixing a vector in the radical

Let `b` be a radical vector of a reflexive bilinear form and choose a linear
functional taking the value one on `b`. The stabilizer of `b` in the isometry
group acts on the quotient by its span. This gives a split extension of
the quotient's isometry group by the additive dual of the quotient.

The kernel consists of shears `x ↦ x + μ([x]) • b`. It acts simply transitively
on the linear forms taking the value one on `b`. For alternating forms, the
difference between transvections along `v + b` and `v` realizes such a shear.

Over the integers, assume there is a functional taking the value one on `b`
and the induced pairing maps the quotient by `ℤ ∙ b` onto its dual. A subgroup
of the stabilizer is then the whole stabilizer if it surjects onto the quotient
isometry group and contains the paired transvections for a family of directions
spanning the quotient. The motivating example is the integral homology of a
connected compact oriented surface with two boundary circles. Either boundary
class is primitive, and capping the boundary circles gives the unimodular
intersection pairing on the quotient.

## References

The kernel, paired transvections and action on normalized covectors generalize
the algebraic argument in Brian Lawrence and Akshay Venkatesh,
*Diophantine problems and p-adic period mappings*, Invent. Math. 221 (2020),
§8.4, Lemma 8.4.
-/

public section

open Module Submodule Multiplicative

namespace LinearMap.IsRefl

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {B : LinearMap.BilinForm R M} {b : M}
variable (hB : LinearMap.IsRefl B) (hb : R ∙ b ≤ LinearMap.ker B)

private theorem fix_span (g : MulAction.stabilizer B.isometryGroup b) :
    (R ∙ b).map g.val.val.toLinearMap = R ∙ b := by
  have he : g.val.val b = b := g.property
  rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap, he]

/-- Action on the quotient by a line in the radical. -/
noncomputable def radicalLineReduction :
    MulAction.stabilizer B.isometryGroup b →*
      (LinearMap.IsRefl.liftQ₂ B (R ∙ b) hB hb).isometryGroup where
  toFun g := ⟨Submodule.Quotient.equiv _ _ g.val.val (fix_span g), by
    apply LinearMap.mem_isometryGroup_iff.mpr
    intro x y
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      induction y using Submodule.Quotient.induction_on with
      | _ y => exact LinearMap.isometryGroup_map_app B g.val x y⟩
  map_one' := by
    refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
    induction x using Submodule.Quotient.induction_on with
    | _ x => rfl
  map_mul' g h := by
    refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
    induction x using Submodule.Quotient.induction_on with
    | _ x => rfl

/-- On representatives, reduction takes the class of the image. -/
@[simp] theorem radicalLineReduction_apply_mk (g : MulAction.stabilizer B.isometryGroup b)
    (x : M) :
    (radicalLineReduction hB hb g).val (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (g.val.val x) :=
  (rfl)

private theorem iso_of_reduction (A : M ≃ₗ[R] M)
    (u : (LinearMap.IsRefl.liftQ₂ B (R ∙ b) hB hb).isometryGroup)
    (hu : ∀ x, (Submodule.Quotient.mk (A x) : M ⧸ R ∙ b) = u.val (Submodule.Quotient.mk x)) :
    A ∈ B.isometryGroup := by
  apply LinearMap.mem_isometryGroup_iff.mpr
  intro x y
  have he := LinearMap.isometryGroup_map_app _ u (Submodule.Quotient.mk x)
    (Submodule.Quotient.mk y)
  rw [← hu, ← hu] at he
  exact he

/-- Shear along the radical vector by a functional on the quotient. -/
noncomputable def radicalLineShear :
    Multiplicative (Dual R (M ⧸ R ∙ b)) →* MulAction.stabilizer B.isometryGroup b where
  toFun μ := by
    let l := μ.toAdd ∘ₗ (R ∙ b).mkQ
    have hl : l b = 0 := by simp [l]
    refine ⟨⟨LinearEquiv.transvection hl, ?_⟩, ?_⟩
    · apply iso_of_reduction hB hb _ 1
      intro x
      rw [LinearEquiv.transvection.apply]
      simp
    exact (LinearEquiv.transvection.apply hl b).trans (by simp [hl])
  map_one' := Subtype.ext (Subtype.ext (LinearEquiv.transvection.of_left_eq_zero b))
  map_mul' μ ν := by
    have hz (η : Multiplicative (Dual R (M ⧸ R ∙ b))) :
        (η.toAdd ∘ₗ (R ∙ b).mkQ) b = 0 := by simp
    exact Subtype.ext (Subtype.ext
      (LinearEquiv.transvection.trans_of_right_eq (hz μ) (hz ν) (by simp)).symm)

/-- The shear adds the value of the functional times the fixed vector. -/
@[simp] theorem radicalLineShear_apply (μ : Multiplicative (Dual R (M ⧸ R ∙ b))) (x : M) :
    (radicalLineShear hB hb μ).val.val x = x + μ.toAdd (Submodule.Quotient.mk x) • b :=
  (rfl)

variable {f : Dual R M}

/-- A functional taking value one on the radical vector recovers the shear parameter. -/
theorem radicalLineShear_injective (hf : f b = 1) :
    Function.Injective (radicalLineShear hB hb) := by
  intro μ ν e
  apply Multiplicative.toAdd.injective
  refine LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    have h := congrArg (fun g : MulAction.stabilizer B.isometryGroup b ↦ f (g.val.val x)) e
    simpa [hf] using h

/-- The shears give the full kernel of reduction modulo the radical line. -/
theorem range_radicalLineShear (hf : f b = 1) :
    (radicalLineShear hB hb).range = (radicalLineReduction hB hb).ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · rintro ⟨μ, rfl⟩
    refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      simp
  intro hg
  let l := f ∘ₗ (g.val.val.toLinearMap - LinearMap.id)
  have he : g.val.val b = b := g.property
  have hl : R ∙ b ≤ LinearMap.ker l :=
    (Submodule.span_singleton_le_iff_mem ..).mpr (by simp [l, he])
  refine ⟨ofAdd ((R ∙ b).liftQ l hl), Subtype.ext (Subtype.ext (LinearEquiv.ext fun x ↦ ?_))⟩
  have hx : g.val.val x - x ∈ R ∙ b := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
      ← radicalLineReduction_apply_mk hB hb, hg]
    exact sub_self _
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
  rw [radicalLineShear_apply, toAdd_ofAdd, Submodule.liftQ_apply]
  simp only [l, LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.id_apply]
  have hparam : f (g.val.val x - x) = r := by
    rw [← hr]
    simp [hf]
  rw [hparam, hr, add_sub_cancel]

/-- Lift an isometry of the quotient by fixing the radical vector and preserving
the chosen functional. This is a section of reduction. -/
noncomputable def radicalLineSection (hf : f b = 1) :
    (LinearMap.IsRefl.liftQ₂ B (R ∙ b) hB hb).isometryGroup →*
      MulAction.stabilizer B.isometryGroup b where
  toFun g := ⟨⟨f.lineLift hf g.val, iso_of_reduction hB hb _ g (f.mk_lineLift hf g.val)⟩,
    f.lineLift_self hf g.val⟩
  map_one' := Subtype.ext (Subtype.ext (map_one (f.lineLift hf)))
  map_mul' g h := Subtype.ext (Subtype.ext (map_mul (f.lineLift hf) g.val h.val))

/-- On vectors the section acts by the lift that fixes the coordinate along the line. -/
@[simp] theorem radicalLineSection_apply (hf : f b = 1)
    (g : (LinearMap.IsRefl.liftQ₂ B (R ∙ b) hB hb).isometryGroup) (x : M) :
    (radicalLineSection hB hb hf g).val.val x = f.lineLift hf g.val x :=
  (rfl)

/-- Reducing the lift recovers the original quotient isometry. -/
@[simp] theorem radicalLineReduction_section (hf : f b = 1)
    (g : (LinearMap.IsRefl.liftQ₂ B (R ∙ b) hB hb).isometryGroup) :
    radicalLineReduction hB hb (radicalLineSection hB hb hf g) = g := by
  refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    rw [radicalLineReduction_apply_mk, radicalLineSection_apply, Dual.mk_lineLift]

/-- The extension of the isometry group of the quotient by its additive dual.
The normalization `f b = 1` makes `r ↦ r • b` injective, so the shears identify the dual
of the quotient with the kernel of reduction. -/
noncomputable def radicalLineExtension (hf : f b = 1) :
    GroupExtension (Multiplicative (Dual R (M ⧸ R ∙ b)))
      (MulAction.stabilizer B.isometryGroup b)
      (LinearMap.IsRefl.liftQ₂ B (R ∙ b) hB hb).isometryGroup where
  inl := radicalLineShear hB hb
  rightHom := radicalLineReduction hB hb
  inl_injective := radicalLineShear_injective hB hb hf
  range_inl_eq_ker_rightHom := range_radicalLineShear hB hb hf
  rightHom_surjective := fun g ↦ ⟨_, radicalLineReduction_section hB hb hf g⟩

/-- The chosen functional splits the extension by selecting a complement to the radical line. -/
noncomputable def radicalLineSplitting (hf : f b = 1) :
    (radicalLineExtension hB hb hf).Splitting :=
  ⟨radicalLineSection hB hb hf, radicalLineReduction_section hB hb hf⟩

/-- The kernel inclusion in the extension is the shear action. -/
@[simp] theorem radicalLineExtension_inl (hf : f b = 1) :
    (radicalLineExtension hB hb hf).inl = radicalLineShear hB hb :=
  (rfl)

/-- The projection of the extension is reduction to the quotient. -/
@[simp] theorem radicalLineExtension_rightHom (hf : f b = 1) :
    (radicalLineExtension hB hb hf).rightHom = radicalLineReduction hB hb :=
  (rfl)

/-- The splitting acts by the lift preserving the chosen functional. -/
@[simp] theorem coe_radicalLineSplitting (hf : f b = 1) :
    ⇑(radicalLineSplitting hB hb hf) = radicalLineSection hB hb hf :=
  (rfl)

/-- If two functionals take the value one on the distinguished vector, then
a unique shear takes the first to the second by precomposition. -/
theorem existsUnique_radicalLineShear_comp {f' : Dual R M} (hf : f b = 1) (hf' : f' b = 1) :
    ∃! μ, ∀ x, f ((radicalLineShear hB hb μ).val.val x) = f' x := by
  have he : R ∙ b ≤ LinearMap.ker (f' - f) :=
    (Submodule.span_singleton_le_iff_mem ..).mpr (by simp [hf, hf'])
  refine ⟨ofAdd ((R ∙ b).liftQ (f' - f) he), ?_, ?_⟩
  · intro x
    simp [hf]
  intro μ h
  apply Multiplicative.toAdd.injective
  refine LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    rw [toAdd_ofAdd, Submodule.liftQ_apply, LinearMap.sub_apply, ← h x]
    simp [hf]

end LinearMap.IsRefl

namespace LinearMap.BilinForm.IsAlt

section Alternating

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M} {b : M}
  (hω : B.IsAlt) (hb : R ∙ b ≤ LinearMap.ker B)

/-- Sliding a transvection direction along the radical vector adds exactly a
shear. We use the convention `T_v^r(x) = x + (r • B(v,x)) • v`. -/
theorem symplecticTransvection_add_radical_mul_inv (v : M) (r : R) :
    hω.symplecticTransvection (v + b) r * (hω.symplecticTransvection v r)⁻¹ =
      ((LinearMap.IsAlt.isRefl hω).radicalLineShear hb
        (ofAdd (r • (LinearMap.IsRefl.liftQ₂ B (R ∙ b) (LinearMap.IsAlt.isRefl hω) hb)
          (Submodule.Quotient.mk v)))).val := by
  have hz : B b = 0 := (Submodule.span_singleton_le_iff_mem ..).mp hb
  rw [mul_inv_eq_iff_eq_mul]
  refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
  rw [Subgroup.coe_mul, mul_apply_eq_comp, hω.symplecticTransvection_apply,
    hω.symplecticTransvection_apply]
  rw [LinearMap.IsRefl.radicalLineShear_apply]
  simp [LinearMap.IsRefl.liftQ₂, hz, hω.self_eq_zero, smul_add, add_assoc]

include hb in
/-- Each signed power of the transvection pair translates along the radical
vector by the exponent times the scaled pairing. -/
theorem zpow_symplecticTransvection_add_radical_mul_inv_apply (v x : M) (r : R) (n : ℤ) :
    (((hω.symplecticTransvection (v + b) r * (hω.symplecticTransvection v r)⁻¹) ^ n :
      B.isometryGroup).val x) = x + (n • r • B v x) • b := by
  rw [hω.symplecticTransvection_add_radical_mul_inv hb, ← Subgroup.coe_zpow, ← map_zpow,
    LinearMap.IsRefl.radicalLineShear_apply]
  simp only [toAdd_zpow, toAdd_ofAdd, LinearMap.smul_apply, LinearMap.IsRefl.liftQ₂,
    LinearMap.liftQ₂_mk]

end Alternating

section Integral

variable {V : Type*} [AddCommGroup V] {ω : LinearMap.BilinForm ℤ V} {u : V}
  (hω : ω.IsAlt) (hu : ℤ ∙ u ≤ LinearMap.ker ω)

private theorem shear_span
    (H : Subgroup (MulAction.stabilizer ω.isometryGroup u)) (S : Set V)
    (hpair : ∀ v ∈ S, ∃ g ∈ H,
      g.val = hω.symplecticTransvection (v + u) 1 * (hω.symplecticTransvection v 1)⁻¹)
    (x : V ⧸ ℤ ∙ u) (hx : x ∈ Submodule.span ℤ ((ℤ ∙ u).mkQ '' S)) :
    (LinearMap.IsAlt.isRefl hω).radicalLineShear hu
      (ofAdd (LinearMap.IsRefl.liftQ₂ ω (ℤ ∙ u) (LinearMap.IsAlt.isRefl hω) hu x)) ∈ H := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨g, hg, he⟩ := hpair v hv
    rw [hω.symplecticTransvection_add_radical_mul_inv hu, one_smul] at he
    exact (Subtype.ext he : g = _) ▸ hg
  | zero => rw [map_zero, ofAdd_zero, map_one]; exact H.one_mem
  | add y z _ _ hy hz =>
    rw [map_add, ofAdd_add, map_mul]
    exact H.mul_mem hy hz
  | smul n y _ hy =>
    rw [map_zsmul, ofAdd_zsmul, map_zpow]
    exact H.zpow_mem hy n

/-- Suppose an integral linear functional takes the value one on the radical vector
`u` and the induced pairing maps the quotient by `ℤ ∙ u` onto its dual. A subgroup
of the stabilizer of `u` is the entire stabilizer if it surjects onto the quotient
isometry group and contains the paired twists for a family spanning the quotient. -/
theorem eq_top_of_map_radicalLineReduction_of_transvections
    {l : Dual ℤ V} (hl : l u = 1)
    (hpairing : Function.Surjective
      (LinearMap.IsRefl.liftQ₂ ω (ℤ ∙ u) (LinearMap.IsAlt.isRefl hω) hu))
    (H : Subgroup (MulAction.stabilizer ω.isometryGroup u))
    (hsurj : H.map ((LinearMap.IsAlt.isRefl hω).radicalLineReduction hu) = ⊤)
    (S : Set V) (hspan : Submodule.span ℤ ((ℤ ∙ u).mkQ '' S) = ⊤)
    (hpair : ∀ v ∈ S, ∃ g ∈ H,
      g.val = hω.symplecticTransvection (v + u) 1 * (hω.symplecticTransvection v 1)⁻¹) :
    H = ⊤ := by
  have hk : ((LinearMap.IsAlt.isRefl hω).radicalLineReduction hu).ker ≤ H := by
    rw [← (LinearMap.IsAlt.isRefl hω).range_radicalLineShear hu hl]
    intro g hg
    obtain ⟨μ, rfl⟩ := MonoidHom.mem_range.mp hg
    obtain ⟨x, hx⟩ := hpairing μ.toAdd
    have hm := shear_span hω hu H S hpair x (by rw [hspan]; exact Submodule.mem_top)
    rw [hx, ofAdd_toAdd] at hm
    exact hm
  rw [← sup_eq_left.mpr hk, ← Subgroup.comap_map_eq, hsurj, Subgroup.comap_top]

end Integral

end LinearMap.BilinForm.IsAlt
