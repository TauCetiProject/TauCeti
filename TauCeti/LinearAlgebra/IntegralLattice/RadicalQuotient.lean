/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.Signature

/-!
# Quotienting an integral lattice by its radical

The rational bilinear form of a possibly degenerate integral lattice descends to the quotient of
its ambient space by its radical. The image of the integral carrier is again a full integral
lattice, and the descended form is nondegenerate. This lets later discriminant-group constructions,
which require nondegeneracy, be applied after discarding exactly the null directions.

The quotient map preserves the rational and integral forms. Evenness descends, and the quotient
has signature `(n₊, 0, n₋)`: its positive and negative indices agree with those of the original
lattice, while its null index vanishes.

## References

* W. Ebeling, *Lattices and Codes*, Chapter 1.

## Main definitions and results

* `TauCeti.IntegralLattice.radicalQuotientForm`: the descended rational bilinear form.
* `TauCeti.IntegralLattice.radicalQuotientForm_mk`: evaluation of the descended form on classes.
* `TauCeti.IntegralLattice.radicalQuotientCarrier`: the image of the integral carrier.
* `TauCeti.IntegralLattice.mem_radicalQuotientCarrier_iff`: representatives of carrier elements.
* `TauCeti.IntegralLattice.radicalQuotient`: the image lattice in the quotient ambient space.
* `TauCeti.IntegralLattice.radicalQuotientMap`: the quotient map on integral carriers.
* `TauCeti.IntegralLattice.radicalQuotientMap_surjective`: the quotient map on carriers
  is surjective.
* `TauCeti.IntegralLattice.radicalQuotientMap_eq_zero_iff`: the map discards exactly the radical.
* `TauCeti.IntegralLattice.radicalQuotientIsometryEquiv`: an isometry of rational forms
  descends to an isometry of radical quotients.
* `TauCeti.IntegralLattice.Isometry.radicalQuotient`: an integral-lattice isometry descends to
  an integral-lattice isometry of radical quotients, with `Isometry.radicalQuotient_mk`.
* `TauCeti.IntegralLattice.form_radicalQuotientMap`: preservation of the rational form.
* `TauCeti.IntegralLattice.integralForm_radicalQuotientMap`: preservation of the integral form.
* `TauCeti.IntegralLattice.radicalQuotient_norm_mk`: preservation of the rational norm.
* `TauCeti.IntegralLattice.integralNorm_radicalQuotientMap`: preservation of the integral norm.
* `TauCeti.IntegralLattice.nondegenerate_radicalQuotientForm`: the descended form is
  nondegenerate.
* `TauCeti.IntegralLattice.nondegenerate_radicalQuotient`: the bilinear form of the
  radical quotient is nondegenerate.
* `TauCeti.IntegralLattice.radical_radicalQuotient_eq_bot`: the quotient radical is trivial.
* `TauCeti.IntegralLattice.IsEven.radicalQuotient`: evenness descends to the quotient.
* `TauCeti.IntegralLattice.sigPos_radicalQuotient`: preservation of the positive index.
* `TauCeti.IntegralLattice.sigNeg_radicalQuotient`: preservation of the negative index.
* `TauCeti.IntegralLattice.signature_radicalQuotient`: the quotient signature is
  `(n₊, 0, n₋)`.
* `TauCeti.IntegralLattice.restrictRadicalQuotientMap`: the canonical surjection from a
  restricted submodule to its radical quotient, with `coe_restrictRadicalQuotientMap_apply`,
  `restrictRadicalQuotientMap_eq_zero_iff`, `restrictRadicalQuotientMap_surjective`, and
  `integralForm_restrictRadicalQuotientMap`.
* `TauCeti.IntegralLattice.restrictRadicalQuotientIsometry`: the quotient is isometric to the
  restriction to a complement of the radical in the submodule.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u

namespace IntegralLattice

variable {V : Type u} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V)

/-- The bilinear form induced on the quotient of the ambient space by the lattice radical. -/
noncomputable def radicalQuotientForm :
    LinearMap.BilinForm ℚ (V ⧸ L.radical) :=
  QuadraticMap.associated (L.form.toQuadraticMap.lift L.radical (by
    rw [L.radical_toQuadraticMap]))

/-- The quotient form evaluated on classes is the original form evaluated on representatives. -/
@[simp]
theorem radicalQuotientForm_mk (x y : V) :
    L.radicalQuotientForm (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = L.form x y := by
  have hsymm : L.form y x = L.form x y := L.isSymm.eq y x
  simp only [radicalQuotientForm, QuadraticMap.associated_apply, ← Submodule.Quotient.mk_add,
    QuadraticMap.lift_mk, LinearMap.BilinMap.toQuadraticMap_apply, map_add,
    LinearMap.add_apply, hsymm]
  rw [invOf_smul_eq_iff, two_smul]
  ring

/-- The form induced on the radical quotient is symmetric. -/
theorem isSymm_radicalQuotientForm : L.radicalQuotientForm.IsSymm := by
  rw [radicalQuotientForm]
  exact ⟨QuadraticMap.associated_isSymm ℚ _⟩

/-- The image of the integral carrier in the quotient by the radical. -/
def radicalQuotientCarrier : Submodule ℤ (V ⧸ L.radical) :=
  L.carrier.map (L.radical.mkQ.restrictScalars ℤ)

/-- A quotient class belongs to the quotient carrier exactly when it has a representative in the
original integral carrier. -/
@[simp]
theorem mem_radicalQuotientCarrier_iff (x : V ⧸ L.radical) :
    x ∈ L.radicalQuotientCarrier ↔
      ∃ y ∈ L.carrier, (Submodule.Quotient.mk y : V ⧸ L.radical) = x := by
  simp only [radicalQuotientCarrier, Submodule.mem_map, LinearMap.restrictScalars_apply,
    Submodule.mkQ_apply]

/-- The image of a full integral carrier in the radical quotient is again a full lattice. -/
instance isFullLattice_radicalQuotientCarrier : L.radicalQuotientCarrier.IsFullLattice ℚ where
  toIsLattice := Submodule.IsLattice.of_fg ℚ (M := L.radicalQuotientCarrier)
    ((Submodule.IsLattice.fg ℚ L.carrier).map _)
  span_eq_top := by
    -- Express the carrier set as the image of the original carrier under the rational projection
    have hcoe : (L.radicalQuotientCarrier : Set (V ⧸ L.radical)) =
        L.radical.mkQ '' (L.carrier : Set V) := by
      ext x
      simp only [SetLike.mem_coe, radicalQuotientCarrier, Submodule.mem_map,
        LinearMap.restrictScalars_apply, Set.mem_image]
    rw [hcoe, ← Submodule.map_span, L.isFullLattice.span_eq_top, Submodule.map_top,
      Submodule.range_mkQ]

/-- The radical quotient of an integral lattice. Its carrier is the image of the original carrier,
and its form is the form induced on the quotient ambient space. -/
noncomputable def radicalQuotient : IntegralLattice (V ⧸ L.radical) :=
  ofSubmodule L.radicalQuotientCarrier L.radicalQuotientForm L.isSymm_radicalQuotientForm
    fun x hx y hy ↦ by
      rw [mem_radicalQuotientCarrier_iff] at hx hy
      obtain ⟨x, hxL, rfl⟩ := hx
      obtain ⟨y, hyL, rfl⟩ := hy
      simpa only [Submodule.mkQ_apply, radicalQuotientForm_mk] using L.le_dual hxL y hyL

@[simp]
theorem radicalQuotient_carrier : L.radicalQuotient.carrier = L.radicalQuotientCarrier := by
  exact ofSubmodule_carrier _ _ _ _

@[simp]
theorem radicalQuotient_form : L.radicalQuotient.form = L.radicalQuotientForm := by
  exact ofSubmodule_form _ _ _ _

/-- The quotient map from the original integral carrier to the radical-quotient carrier. -/
noncomputable def radicalQuotientMap : L →ₗ[ℤ] L.radicalQuotient :=
  L.radical.mkQ.restrictScalars ℤ |>.domRestrict L.carrier |>.codRestrict
    L.radicalQuotient.carrier fun x ↦ by
      rw [radicalQuotient_carrier]
      exact Submodule.mem_map.mpr ⟨x, x.property, rfl⟩

/-- Evaluation rule for the radical quotient map. -/
@[simp]
theorem radicalQuotientMap_apply (x : L) :
    (L.radicalQuotientMap x : V ⧸ L.radical) = Submodule.Quotient.mk (x : V) :=
  by simp [radicalQuotientMap]

/-- The radical quotient map on integral lattices is surjective. -/
theorem radicalQuotientMap_surjective : Function.Surjective L.radicalQuotientMap := by
  rintro ⟨x, hx⟩
  rw [radicalQuotient_carrier, mem_radicalQuotientCarrier_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨⟨y, hy⟩, Subtype.ext (L.radicalQuotientMap_apply ⟨y, hy⟩)⟩

/-- A lattice vector maps to zero exactly when its ambient vector belongs to the radical. -/
@[simp]
theorem radicalQuotientMap_eq_zero_iff (x : L) :
    L.radicalQuotientMap x = 0 ↔ (x : V) ∈ L.radical := by
  rw [Subtype.ext_iff]
  simp only [radicalQuotientMap_apply, Submodule.coe_zero, Submodule.Quotient.mk_eq_zero]

section Isometry

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- An isometry of rational forms descends to an isometry of their radical quotients. -/
noncomputable def radicalQuotientIsometryEquiv (L : IntegralLattice V) {M : IntegralLattice W}
    (e : L.form.IsometryEquiv M.form) :
    L.radicalQuotient.form.IsometryEquiv M.radicalQuotient.form where
  toLinearEquiv := Submodule.Quotient.equiv _ _ e.toLinearEquiv (map_radical_of_isometryEquiv e)
  map_app' x y := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    -- Expose the linear equivalence used by the bilinear isometry's structure fields.
    change M.radicalQuotient.form (Submodule.Quotient.equiv _ _ _ (map_radical_of_isometryEquiv e)
      (Submodule.Quotient.mk x)) (Submodule.Quotient.equiv _ _ _ (map_radical_of_isometryEquiv e)
      (Submodule.Quotient.mk y)) = _
    simpa only [radicalQuotient_form, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
      radicalQuotientForm_mk, LinearEquiv.coe_toLinearMap,
      LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv] using e.map_app y x

/-- The induced rational isometry sends a class to the class of the image of its representative. -/
@[simp]
theorem radicalQuotientIsometryEquiv_mk (L : IntegralLattice V) {M : IntegralLattice W}
    (e : L.form.IsometryEquiv M.form) (x : V) :
    L.radicalQuotientIsometryEquiv e (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) :=
  (rfl)

/-- An integral-lattice isometry descends to an integral-lattice isometry of radical quotients. -/
noncomputable def Isometry.radicalQuotient {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) : Isometry L.radicalQuotient M.radicalQuotient where
  toIsometryEquiv := L.radicalQuotientIsometryEquiv e.toIsometryEquiv
  map_carrier := by
    ext z
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
      radicalQuotient_carrier, mem_radicalQuotientCarrier_iff]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, (e.apply_mem_carrier_iff x).2 hx,
        (radicalQuotientIsometryEquiv_mk _ _ _).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective y
      exact ⟨_, ⟨x, (e.apply_mem_carrier_iff x).1 hy, rfl⟩,
        radicalQuotientIsometryEquiv_mk _ _ _⟩

/-- The descended isometry sends a class to the class of the image of its representative. -/
@[simp]
theorem Isometry.radicalQuotient_mk {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) (x : V) :
    e.radicalQuotient (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) :=
  radicalQuotientIsometryEquiv_mk _ _ _

end Isometry

/-- The radical quotient map preserves the rational bilinear form. -/
theorem form_radicalQuotientMap (x y : L) :
    L.radicalQuotient.form (L.radicalQuotientMap x) (L.radicalQuotientMap y) = L.form x y :=
  by simp only [radicalQuotient_form, radicalQuotientMap_apply, radicalQuotientForm_mk]

/-- The radical quotient map preserves the integral bilinear form. -/
@[simp]
theorem integralForm_radicalQuotientMap (x y : L) :
    L.radicalQuotient.integralForm (L.radicalQuotientMap x) (L.radicalQuotientMap y) =
      L.integralForm x y := by
  apply Int.cast_injective (α := ℚ)
  simp only [integralForm_cast, form_radicalQuotientMap]

/-- The radical quotient preserves the rational norm on representatives. -/
@[simp]
theorem radicalQuotient_norm_mk (x : V) :
    L.radicalQuotient.norm (Submodule.Quotient.mk x) = L.norm x := by
  simp only [norm_apply, radicalQuotient_form, radicalQuotientForm_mk]

/-- The radical quotient map preserves the integral norm. -/
@[simp]
theorem integralNorm_radicalQuotientMap (x : L) :
    L.radicalQuotient.integralNorm (L.radicalQuotientMap x) = L.integralNorm x := by
  simp only [integralNorm_apply, integralForm_radicalQuotientMap]

/-- The form on the radical quotient is nondegenerate. -/
theorem nondegenerate_radicalQuotientForm : L.radicalQuotientForm.Nondegenerate := by
  let _ := L.finiteDimensional
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]
  rw [Submodule.eq_bot_iff]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [L.mem_radical_iff]
    intro y
    have hxy := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) (Submodule.Quotient.mk y)
    simpa only [radicalQuotientForm_mk, LinearMap.zero_apply] using hxy

/-- The bilinear form of the radical quotient is nondegenerate. -/
theorem nondegenerate_radicalQuotient : L.radicalQuotient.form.Nondegenerate := by
  rw [radicalQuotient_form]
  exact L.nondegenerate_radicalQuotientForm

/-- The radical of the quotient lattice is trivial. -/
@[simp]
theorem radical_radicalQuotient_eq_bot : L.radicalQuotient.radical = ⊥ := by
  rw [← L.radicalQuotient.radical_toQuadraticMap,
    LinearMap.BilinForm.radical_toQuadraticMap L.radicalQuotient.form
      L.radicalQuotient.isSymm, radicalQuotient_form]
  exact L.nondegenerate_radicalQuotientForm.ker_eq_bot

/-- Evenness passes from an integral lattice to its radical quotient. -/
theorem IsEven.radicalQuotient (hL : L.IsEven) : L.radicalQuotient.IsEven := by
  rw [L.radicalQuotient.isEven_iff_forall_norm]
  rintro ⟨x, hx⟩
  rw [L.radicalQuotient_carrier] at hx
  rw [L.mem_radicalQuotientCarrier_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simpa only [Submodule.mkQ_apply, radicalQuotient_norm_mk] using
    hL.exists_norm_eq_two_mul ⟨y, hy⟩

/-- The positive index is unchanged after quotienting by the radical. -/
@[simp]
theorem sigPos_radicalQuotient : L.radicalQuotient.sigPos = L.sigPos := by
  let _ := L.finiteDimensional
  dsimp only [sigPos]
  rw [radicalQuotient_form, radicalQuotientForm,
    QuadraticMap.toQuadraticMap_associated ℚ]
  exact QuadraticForm.sigPos_lift L.form.toQuadraticMap L.radical L.radical_toQuadraticMap.ge

/-- The negative index is unchanged after quotienting by the radical. -/
@[simp]
theorem sigNeg_radicalQuotient : L.radicalQuotient.sigNeg = L.sigNeg := by
  let _ := L.finiteDimensional
  dsimp only [sigNeg]
  rw [radicalQuotient_form, radicalQuotientForm,
    QuadraticMap.toQuadraticMap_associated ℚ]
  exact QuadraticForm.sigNeg_lift L.form.toQuadraticMap L.radical L.radical_toQuadraticMap.ge

/-- The radical quotient has the same positive and negative indices as the original lattice and
zero null index. -/
@[simp]
theorem signature_radicalQuotient :
    L.radicalQuotient.signature = (L.sigPos, 0, L.sigNeg) := by
  have hnull : L.radicalQuotient.sigNull = 0 := by
    rw [← L.radicalQuotient.radical_eq_bot_iff_sigNull_eq_zero]
    exact L.radical_radicalQuotient_eq_bot
  simp only [signature, L.sigPos_radicalQuotient, L.sigNeg_radicalQuotient, hnull]

/-- The restricted pairing on a lattice vector and a pure tensor. -/
theorem form_restrictCarrierEquiv_tmul (L : IntegralLattice V) (S : Submodule ℤ L)
    (x y : S) (q : ℚ) :
    (L.restrict S).form (L.restrictCarrierEquiv S x) (q ⊗ₜ[ℤ] y) = q * L.integralForm x y := by
  simp only [coe_restrictCarrierEquiv_apply, ← L.form_restrictMap, restrictMap_tmul, one_smul,
    map_smul, smul_eq_mul, L.integralForm_cast]

/-- A vector of a restricted integral lattice belongs to the radical if and only if it is
orthogonal to every vector of the submodule. -/
theorem one_tmul_mem_radical_restrict_iff (L : IntegralLattice V) (S : Submodule ℤ L)
    (x : S) :
    (1 : ℚ) ⊗ₜ[ℤ] x ∈ (L.restrict S).radical ↔
      ∀ y : S, L.integralForm x y = 0 := by
  rw [← coe_restrictCarrierEquiv_apply, mem_radical_iff]
  constructor
  · intro hx y
    have h := hx (1 ⊗ₜ[ℤ] y)
    rw [form_restrictCarrierEquiv_tmul, one_mul] at h
    exact Int.cast_injective (α := ℚ) h
  · intro hx z
    induction z using TensorProduct.inductionOn with
    | tmul q y =>
      simp only [form_restrictCarrierEquiv_tmul, hx y, Int.cast_zero, mul_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]

/-! ### The radical quotient of a restriction -/

section Restrict

/-- A vector in the restricted radical pairs trivially with the image of the restriction. -/
theorem form_restrictMap_eq_zero_of_mem_radical (L : IntegralLattice V)
    {S : Submodule ℤ L} {x : S} (hx : (L.restrictCarrierEquiv S x : ℚ ⊗[ℤ] S) ∈
      (L.restrict S).radical) (z : ℚ ⊗[ℤ] S) :
    L.form ((x : L) : V) (L.restrictMap S z) = 0 := by
  simpa only [← L.form_restrictMap, coe_restrictCarrierEquiv_apply, restrictMap_tmul, one_smul]
    using ((L.restrict S).mem_radical_iff _).mp hx z

variable (S : Submodule ℤ L)

/-- The canonical surjection from a submodule of an integral lattice to the radical quotient of
the restricted lattice. -/
noncomputable def restrictRadicalQuotientMap (L : IntegralLattice V) (S : Submodule ℤ L) :
    S →ₗ[ℤ] (L.restrict S).radicalQuotient :=
  (L.restrict S).radicalQuotientMap.comp (L.restrictCarrierEquiv S).toLinearMap

/-- Evaluation rule for `restrictRadicalQuotientMap`. -/
@[simp]
theorem coe_restrictRadicalQuotientMap_apply (L : IntegralLattice V) (S : Submodule ℤ L)
    (x : S) :
    (L.restrictRadicalQuotientMap S x : (ℚ ⊗[ℤ] S) ⧸ (L.restrict S).radical) =
      Submodule.Quotient.mk (1 ⊗ₜ[ℤ] x) := by
  simp [restrictRadicalQuotientMap]

/-- An element of a submodule maps to zero in the restricted radical quotient iff its unit pure
tensor lies in the restricted radical. -/
@[simp]
theorem restrictRadicalQuotientMap_eq_zero_iff (L : IntegralLattice V) (S : Submodule ℤ L)
    (x : S) :
    L.restrictRadicalQuotientMap S x = 0 ↔ (1 : ℚ) ⊗ₜ[ℤ] x ∈ (L.restrict S).radical := by
  simp [restrictRadicalQuotientMap]

/-- The canonical map from a submodule to its restricted radical quotient is surjective. -/
theorem restrictRadicalQuotientMap_surjective (L : IntegralLattice V) (S : Submodule ℤ L) :
    Function.Surjective (L.restrictRadicalQuotientMap S) :=
  (L.restrict S).radicalQuotientMap_surjective.comp (L.restrictCarrierEquiv S).surjective

/-- The canonical map from a submodule to its restricted radical quotient preserves the integral
bilinear form. -/
@[simp]
theorem integralForm_restrictRadicalQuotientMap (L : IntegralLattice V) (S : Submodule ℤ L)
    (x y : S) :
    (L.restrict S).radicalQuotient.integralForm
        (L.restrictRadicalQuotientMap S x) (L.restrictRadicalQuotientMap S y) =
      L.integralForm x y := by
  simp [restrictRadicalQuotientMap]

/-- `restrictRadicalQuotientMap` is `radicalQuotientMap` composed with the carrier equivalence of
the restriction. -/
theorem restrictRadicalQuotientMap_def :
    L.restrictRadicalQuotientMap S =
      (L.restrict S).radicalQuotientMap.comp (L.restrictCarrierEquiv S).toLinearMap :=
  (rfl)

/-- Evaluation of `restrictRadicalQuotientMap` through `radicalQuotientMap`. -/
theorem restrictRadicalQuotientMap_apply (x : S) :
    L.restrictRadicalQuotientMap S x =
      (L.restrict S).radicalQuotientMap (L.restrictCarrierEquiv S x) := by
  rw [restrictRadicalQuotientMap_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

/-- The kernel of `restrictRadicalQuotientMap` consists of the vectors of `S` orthogonal to all
of `S`. -/
theorem restrictRadicalQuotientMap_eq_zero_iff_forall (x : S) :
    L.restrictRadicalQuotientMap S x = 0 ↔ ∀ y : S, L.integralForm x y = 0 := by
  rw [restrictRadicalQuotientMap_eq_zero_iff, one_tmul_mem_radical_restrict_iff]

variable {L S} {P : Submodule ℤ L} (hle : P ≤ S)
  (hP : IsCompl (P.comap S.subtype) (LinearMap.ker (L.restrictRadicalQuotientMap S)))

include hP in
private theorem bijective_restrictRadicalQuotientMap_comp_inclusion :
    Function.Bijective
      (((L.restrictRadicalQuotientMap S).comp (Submodule.inclusion hle)).comp
        (L.restrictCarrierEquiv P).symm.toLinearMap) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (L.restrictCarrierEquiv P).surjective x
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.comp_apply] at hx
    have hy : Submodule.inclusion hle y ∈ P.comap S.subtype := by
      rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_inclusion]
      exact y.property
    have hy0 := Submodule.disjoint_def.mp hP.disjoint _ hy (LinearMap.mem_ker.mpr hx)
    rw [(map_eq_zero_iff _ (Submodule.inclusion_injective hle)).mp hy0, map_zero]
  · obtain ⟨x, rfl⟩ := L.restrictRadicalQuotientMap_surjective S z
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hP.sup_eq_top ▸ Submodule.mem_top :
      x ∈ P.comap S.subtype ⊔ LinearMap.ker (L.restrictRadicalQuotientMap S))
    refine ⟨L.restrictCarrierEquiv P ⟨a, by simpa using ha⟩, ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.comp_apply, map_add, LinearMap.mem_ker.mp hb, add_zero]
    exact congrArg _ (Subtype.ext (Submodule.coe_inclusion hle _))

/-- If `P ≤ S` and `P` is a complement, inside `S`, of the kernel of the projection
`S → (L.restrict S).radicalQuotient`, then this radical quotient is isometric to `L.restrict P`. -/
noncomputable def restrictRadicalQuotientIsometry :
    Isometry (L.restrict S).radicalQuotient (L.restrict P) :=
  (Isometry.ofCarrierEquiv (LinearEquiv.ofBijective _
      (bijective_restrictRadicalQuotientMap_comp_inclusion hle hP)) fun x y ↦ by
    obtain ⟨x', rfl⟩ := (L.restrictCarrierEquiv P).surjective x
    obtain ⟨y', rfl⟩ := (L.restrictCarrierEquiv P).surjective y
    simp only [LinearEquiv.ofBijective_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, integralForm_restrictRadicalQuotientMap,
      integralForm_restrictCarrierEquiv, Submodule.coe_inclusion]).symm

/-- The inverse carrier equivalence of `restrictRadicalQuotientIsometry` sends a vector of `P`
to its class in the radical quotient of `L.restrict S`. -/
@[simp]
theorem restrictRadicalQuotientIsometry_carrierEquiv_symm_apply (y : P) :
    (restrictRadicalQuotientIsometry hle hP).carrierEquiv.symm (L.restrictCarrierEquiv P y) =
      L.restrictRadicalQuotientMap S (Submodule.inclusion hle y) := by
  simp [restrictRadicalQuotientIsometry, Isometry.carrierEquiv_symm]

/-- The quotient isometry sends a class represented in the complement to that representative. -/
@[simp]
theorem restrictRadicalQuotientIsometry_carrierEquiv_apply (y : P) :
    (restrictRadicalQuotientIsometry hle hP).carrierEquiv
        (L.restrictRadicalQuotientMap S (Submodule.inclusion hle y)) =
      L.restrictCarrierEquiv P y := by
  rw [← restrictRadicalQuotientIsometry_carrierEquiv_symm_apply hle hP,
    LinearEquiv.apply_symm_apply]

/-- A functional normalized at a generator of the radical splits the quotient projection
when its associated projection takes values in the given submodule. -/
theorem isCompl_comap_ker_restrictRadicalQuotientMap (L : IntegralLattice V)
    {S : Submodule ℤ L} {v : L} (hv : v ∈ S)
    (hz : ∀ x : S, L.restrictRadicalQuotientMap S x = 0 ↔ (x : L) ∈ ℤ ∙ v)
    (P : Submodule ℤ L) (φ : L →ₗ[ℤ] ℤ) (hφ : φ v = 1)
    (hker : P ≤ LinearMap.ker φ) (hproj : ∀ u : S, (u : L) - φ u • v ∈ P) :
    IsCompl (P.comap S.subtype) (LinearMap.ker (L.restrictRadicalQuotientMap S)) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hx hx0 ↦ ?_, codisjoint_iff.mpr ?_⟩
  · obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp ((hz x).mp (LinearMap.mem_ker.mp hx0))
    have h0 : φ (x : L) = 0 := LinearMap.mem_ker.mp (hker (by simpa using hx))
    rw [← hk, map_zsmul, smul_eq_mul, hφ, mul_one] at h0
    rw [h0, zero_smul] at hk
    exact Subtype.ext hk.symm
  · refine eq_top_iff.mpr fun u _ ↦ Submodule.mem_sup.mpr
      ⟨u - φ u • ⟨v, hv⟩, by simpa using hproj u, φ u • ⟨v, hv⟩, ?_, sub_add_cancel _ _⟩
    exact LinearMap.mem_ker.mpr ((hz _).mpr (Submodule.mem_span_singleton.mpr ⟨φ u, by simp⟩))

end Restrict

end IntegralLattice

end TauCeti
