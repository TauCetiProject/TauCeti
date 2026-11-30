/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Functional

/-!
# Parameter-first readout of functionals of parametrized operations

Let `A`, `L` and `B` be cochain complexes of modules over a commutative ring `R`, with dual complex
`B∨ = Hom(B, R[0])`. A count over a family of moduli spaces parametrized by an oriented chain `P`
is a functional on the external kernel `A ⊗ L ⊗ B∨`, ordered as the input, then the orientation
line `L = det(P)` of the parameter, then the dual of the output. This file reads such a
functional as an operator from `A` to `B` for each element `ℓ` of `L`, with the parameter read
first.

**The readout.** The functional `w` on `(A ⊗ L) ⊗ B∨` is first read as an operator `A ⊗ L ⟶ B`
with `A ⊗ L` as its input (`TauCeti.linearHomComplexTensorDualIso`); precomposing with the Koszul
interchange `L ⊗ A ≅ A ⊗ L` and currying gives `ℓ ↦ T_ℓ`, a cochain from `L` to `Hom(A, B)`. The
second step, `TauCeti.linearHomComplexCurryRightIso A L B : Hom(A ⊗ L, B) ≅ Hom(L, Hom(A, B))`,
needs no reflexivity, and multiplies the value at `a ⊗ ℓ` by the Koszul sign `(-1)^(p r)` of moving
`ℓ` in `Lʳ` past `a` in `Aᵖ` (`TauCeti.linearHomComplexCurryRightIso_hom_f_apply_v_apply`). The
composite is an isomorphism of complexes

`TauCeti.linearHomComplexParameterReadoutIso A L B : ((A ⊗ L) ⊗ B∨)∨ ≅ Hom(L, Hom(A, B))`.

**Its coefficient.** For `w` of degree `m`, `ℓ` in `Lʳ`, `a` in `Aᵖ` and a form `φ` on `B^(r+p+m)`,

`φ (T_ℓ a) = (-1)^(p r + r + p + m) w ((a ⊗ ℓ) ⊗ φ)`

(`TauCeti.linearDualXEquiv_linearHomComplexParameterReadoutIso_hom_f_apply`). Relative to the
operator `A ⊗ L ⟶ B` read with the input first, the parameter-first reading differs by the Koszul
sign `(-1)^(p r)` of moving `ℓ` past `a`
(`TauCeti.linearHomComplexParameterReadoutIso_hom_f_apply_v_apply`), and that operator carries the
sign `(-1)^(r + p + m)` of the chain-compatible bidual map in the degree of its output
(`TauCeti.linearDualXEquiv_linearHomComplexTensorDualIso_hom_f_apply`). For a count functional,
of degree `m = 0`, on an input of homological degree `i = -p` and a parameter line of homological
degree `j = -r`, the coefficient is `(-1)^(i + j + i j)`. With no parameter, `r = 0`, it is the
coefficient `(-1)^(p + m)` of the input-first reading; for an input of degree `0` and a
one-dimensional parameter, `r = -1`, it is `-1` in degree `m = 0`.

**The Hom differential.** Since the readout is an isomorphism of complexes, it intertwines the
dual differential `δ` of functionals, `w ↦ (-1)^(m + 1) w ∘ d` in degree `m`, with the
differential of `Hom(L, Hom(A, B))`. At an element `ℓ` with `d ℓ = 0`, such as an element of an
orientation line with zero differential, the operator of the boundary of `w` is the Hom
differential of the operator of `w`,

`T_ℓ(δ w) = d_B ∘ T_ℓ(w) - (-1)^k T_ℓ(w) ∘ d_A`

for `T_ℓ(w)` of degree `k` (`TauCeti.linearHomComplexParameterReadoutIso_hom_f_d_apply`, with
Mathlib's differential `CochainComplex.HomComplex.δ` of cochains). So a parametrized functional
whose boundary is a prescribed functional gives an operator whose Hom differential is the
operator of that functional, read with the same convention.

## Main definitions

* `TauCeti.linearHomComplexCurryRightIso`: the isomorphism `Hom(A ⊗ L, B) ≅ Hom(L, Hom(A, B))`
  currying the right factor of the source.
* `TauCeti.linearHomComplexParameterReadoutIso`: the parameter-first readout
  `((A ⊗ L) ⊗ B∨)∨ ≅ Hom(L, Hom(A, B))`.

## Main results

* `TauCeti.linearHomComplexCurryRightIso_hom_f_apply_v_apply`: currying the right factor is
  `(-1)^(p r)` times evaluation at `a ⊗ ℓ`, and
  `TauCeti.linearHomComplexCurryRightIso_inv_f_apply_v_apply` evaluates its inverse.
* `TauCeti.linearHomComplexParameterReadoutIso_hom_f_apply_v_apply`: the parameter-first reading
  is `(-1)^(p r)` times the input-first reading of `A ⊗ L`.
* `TauCeti.linearDualXEquiv_linearHomComplexParameterReadoutIso_hom_f_apply` and
  `TauCeti.linearDualXEquiv_linearHomComplexParameterReadoutIso_inv_f_apply`: the coefficient
  `(-1)^(p r + r + p + m)` of the readout and of its inverse.
* `TauCeti.linearHomComplexParameterReadoutIso_hom_f_d_apply`: the readout of the boundary of a
  functional is the Hom differential of its readout.

## References

* C. A. Weibel, *An introduction to homological algebra*, Section 2.7, on the Hom and tensor
  complexes and their sign conventions.
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory CochainComplex
  CochainComplex.HomComplex
open scoped TensorProduct

namespace TauCeti

universe v

variable {R : Type v} [CommRing R]

section CurryRight

variable (A L B : CochainComplex (ModuleCat.{v} R) ℤ)

/-- **Currying the right factor.** A cochain `A ⊗ L ⟶ B` is precomposed with the Koszul
interchange `L ⊗ A ≅ A ⊗ L` and curried into a cochain from `L` to `Hom(A, B)`. -/
noncomputable def linearHomComplexCurryRightIso :
    linearHomComplex R (A ⊗ L) B ≅ linearHomComplex R L (linearHomComplex R A B) :=
  ((linearHomComplexFunctor R).mapIso (β_ L A).op).app B ≪≫ linearHomComplexCurryIso L A B

/-- Currying the right factor is precomposition with the interchange `L ⊗ A ⟶ A ⊗ L`, then
currying. -/
theorem linearHomComplexCurryRightIso_hom :
    (linearHomComplexCurryRightIso A L B).hom =
      linearHomComplexPrecomp R (β_ L A).hom B ≫ (linearHomComplexCurryIso L A B).hom :=
  (rfl)

/-- Uncurrying the right factor is uncurrying, then precomposition with the interchange
`A ⊗ L ⟶ L ⊗ A`. -/
theorem linearHomComplexCurryRightIso_inv :
    (linearHomComplexCurryRightIso A L B).inv =
      (linearHomComplexCurryIso L A B).inv ≫ linearHomComplexPrecomp R (β_ L A).inv B :=
  (rfl)

variable {A L B}

/-- **The Koszul sign of currying the right factor.** The curried form of a cochain `f` from
`A ⊗ L` to `B` takes `ℓ` in `Lʳ` and `a` in `Aᵖ` to `(-1)^(p r)` times the value of `f` at `a ⊗ ℓ`:
the Koszul sign of moving `ℓ` past `a`. -/
theorem linearHomComplexCurryRightIso_hom_f_apply_v_apply {m r p : ℤ}
    (f : (linearHomComplex R (A ⊗ L) B).X m) (l : L.X r) (a : A.X p) :
    ((((((linearHomComplexCurryRightIso A L B).hom.f m).hom f :
        Cochain L (linearHomComplex R A B) m).v r (r + m) rfl).hom l :
          Cochain A B (r + m)).v p (r + p + m) (by omega)).hom a =
      (p * r).negOnePow • ((f : Cochain (A ⊗ L) B m).v (r + p) (r + p + m) rfl).hom
        ((HomologicalComplex.ιTensorObj A L p r (r + p) (add_comm p r)).hom (a ⊗ₜ l)) := by
  have hβ := congrArg (fun g => g.hom (l ⊗ₜ a))
    (HomologicalComplex.ιTensorObj_tensorBraiding_hom_f L A r p (r + p) rfl)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ComplexShape.σ_up_ℤ, Units.smul_def,
    ModuleCat.hom_zsmul, LinearMap.smul_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply] at hβ
  rw [linearHomComplexCurryRightIso_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, linearHomComplexCurryIso_hom_f_apply,
    Cochain.curry_v_hom_apply_v_hom_apply _ rfl l _ a rfl, linearHomComplexPrecomp_f_apply,
    Cochain.zero_cochain_comp_v _ _ _ _ rfl, Cochain.ofHom_v]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, braiding_eq_tensorBraiding, hβ, map_zsmul,
    mul_comm r p, Units.smul_def]

/-- **The Koszul sign of uncurrying the right factor.** The uncurried form of a cochain
`ℓ ↦ T_ℓ` from `L` to `Hom(A, B)` takes `a ⊗ ℓ`, for `a` in `Aᵖ` and `ℓ` in `Lʳ`, to `(-1)^(p r)`
times `T_ℓ a`. -/
@[simp]
theorem linearHomComplexCurryRightIso_inv_f_apply_v_apply {m r p : ℤ}
    (T : (linearHomComplex R L (linearHomComplex R A B)).X m) (l : L.X r) (a : A.X p) :
    (dsimp% only [linearHomComplex_X]
      ((((linearHomComplexCurryRightIso A L B).inv.f m).hom T :
        Cochain (A ⊗ L) B m).v (r + p) (r + p + m) rfl).hom
          ((HomologicalComplex.ιTensorObj A L p r (r + p) (add_comm p r)).hom (a ⊗ₜ l))) =
      (p * r).negOnePow • ((((T : Cochain L (linearHomComplex R A B) m).v r (r + m) rfl).hom l :
        Cochain A B (r + m)).v p (r + p + m) (by omega)).hom a := by
  have := linearHomComplexCurryRightIso_hom_f_apply_v_apply
    (((linearHomComplexCurryRightIso A L B).inv.f m).hom T) l a
  have hT : ((linearHomComplexCurryRightIso A L B).hom.f m).hom
      (((linearHomComplexCurryRightIso A L B).inv.f m).hom T) = T :=
    Iso.inv_hom_id_apply (HomologicalComplex.Hom.isoApp (linearHomComplexCurryRightIso A L B) m) T
  rw [hT] at this
  rw [this, smul_smul, Int.units_mul_self, one_smul]

end CurryRight

variable (A L B : CochainComplex (ModuleCat.{v} R) ℤ) [∀ p, Module.IsReflexive R (B.X p)]

/-- **The parameter-first readout.** A functional on `(A ⊗ L) ⊗ B∨` is read as an operator
`A ⊗ L ⟶ B` (`TauCeti.linearHomComplexTensorDualIso`), precomposed with the Koszul interchange
`L ⊗ A ≅ A ⊗ L` and curried into a cochain from `L` to `Hom(A, B)`
(`TauCeti.linearHomComplexCurryRightIso`): its value at `ℓ` is the operator of the functional with
the parameter `ℓ` read first. -/
noncomputable def linearHomComplexParameterReadoutIso :
    linearDual R ((A ⊗ L) ⊗ linearDual R B) ≅ linearHomComplex R L (linearHomComplex R A B) :=
  linearHomComplexTensorDualIso (A ⊗ L) B ≪≫ linearHomComplexCurryRightIso A L B

/-- The parameter-first readout is the input-first readout of `A ⊗ L`, then currying of the right
factor. -/
theorem linearHomComplexParameterReadoutIso_hom :
    (linearHomComplexParameterReadoutIso A L B).hom =
      (linearHomComplexTensorDualIso (A ⊗ L) B).hom ≫ (linearHomComplexCurryRightIso A L B).hom :=
  (rfl)

/-- The functional of a cochain from `L` to `Hom(A, B)` is its uncurried form, with the right factor
uncurried, read as a functional on `(A ⊗ L) ⊗ B∨`. -/
theorem linearHomComplexParameterReadoutIso_inv :
    (linearHomComplexParameterReadoutIso A L B).inv =
      (linearHomComplexCurryRightIso A L B).inv ≫ (linearHomComplexTensorDualIso (A ⊗ L) B).inv :=
  (rfl)

variable {A L B}

/-- **Parameter first versus input first.** The operator `T_ℓ` of a functional `w` at `ℓ` in `Lʳ`
takes `a` in `Aᵖ` to `(-1)^(p r)` times the value at `a ⊗ ℓ` of the operator `A ⊗ L ⟶ B` read from
`w` with `A ⊗ L` as its input: the Koszul sign of moving `ℓ` past `a`. -/
theorem linearHomComplexParameterReadoutIso_hom_f_apply_v_apply {m r p : ℤ}
    (w : (linearDual R ((A ⊗ L) ⊗ linearDual R B)).X m) (l : L.X r) (a : A.X p) :
    ((((((linearHomComplexParameterReadoutIso A L B).hom.f m).hom w :
        Cochain L (linearHomComplex R A B) m).v r (r + m) rfl).hom l :
          Cochain A B (r + m)).v p (r + p + m) (by omega)).hom a =
      (p * r).negOnePow • ((((linearHomComplexTensorDualIso (A ⊗ L) B).hom.f m).hom w :
        Cochain (A ⊗ L) B m).v (r + p) (r + p + m) rfl).hom
          ((HomologicalComplex.ιTensorObj A L p r (r + p) (add_comm p r)).hom (a ⊗ₜ l)) :=
  linearHomComplexCurryRightIso_hom_f_apply_v_apply _ l a

/-- **The coefficient of the parameter-first readout.** The operator `T_ℓ` of a functional `w` of
degree `m` at `ℓ` in `Lʳ` satisfies `φ (T_ℓ a) = (-1)^(p r + r + p + m) w ((a ⊗ ℓ) ⊗ φ)` for `a` in
`Aᵖ` and a form `φ` on `B^(r + p + m)`, of degree `q = -(r + p + m)`. -/
theorem linearDualXEquiv_linearHomComplexParameterReadoutIso_hom_f_apply {m r p q : ℤ}
    (h : r + p + m + q = 0) (w : (linearDual R ((A ⊗ L) ⊗ linearDual R B)).X m) (l : L.X r)
    (a : A.X p) (φ : (linearDual R B).X q) :
    linearDualXEquiv B h φ
      (((((((linearHomComplexParameterReadoutIso A L B).hom.f m).hom w :
        Cochain L (linearHomComplex R A B) m).v r (r + m) rfl).hom l :
          Cochain A B (r + m)).v p (r + p + m) (by omega)).hom a) =
      (p * r + (r + p + m)).negOnePow • linearDualXEquiv ((A ⊗ L) ⊗ linearDual R B)
        (by omega : r + p + q + m = 0) w
        ((HomologicalComplex.ιTensorObj (A ⊗ L) (linearDual R B) (r + p) q (r + p + q) rfl).hom
          ((HomologicalComplex.ιTensorObj A L p r (r + p) (add_comm p r)).hom (a ⊗ₜ l) ⊗ₜ φ)) := by
  rw [linearHomComplexParameterReadoutIso_hom_f_apply_v_apply, Units.smul_def, map_zsmul,
    linearDualXEquiv_linearHomComplexTensorDualIso_hom_f_apply h, Units.smul_def, smul_smul,
    ← Units.val_mul, ← Int.negOnePow_add, Units.smul_def]

/-- **The functional of a parametrized operator.** The functional `w` of a cochain `ℓ ↦ T_ℓ` of
degree `m` from `L` to `Hom(A, B)` takes the value
`w ((a ⊗ ℓ) ⊗ φ) = (-1)^(p r + r + p + m) φ (T_ℓ a)` on `a` in `Aᵖ`, `ℓ` in `Lʳ` and a form `φ`
on `B^(r + p + m)`. -/
@[simp]
theorem linearDualXEquiv_linearHomComplexParameterReadoutIso_inv_f_apply {m r p q : ℤ}
    (h : r + p + m + q = 0) (T : (linearHomComplex R L (linearHomComplex R A B)).X m)
    (l : L.X r) (a : A.X p) (φ : (linearDual R B).X q) :
    (dsimp% only [linearHomComplex_X]
      linearDualXEquiv ((A ⊗ L) ⊗ linearDual R B) (by omega : r + p + q + m = 0)
        (((linearHomComplexParameterReadoutIso A L B).inv.f m).hom T)
        ((HomologicalComplex.ιTensorObj (A ⊗ L) (linearDual R B) (r + p) q (r + p + q) rfl).hom
          ((HomologicalComplex.ιTensorObj A L p r (r + p) (add_comm p r)).hom (a ⊗ₜ l) ⊗ₜ φ))) =
      (p * r + (r + p + m)).negOnePow • linearDualXEquiv B h φ
        (((((T : Cochain L (linearHomComplex R A B) m).v r (r + m) rfl).hom l :
          Cochain A B (r + m)).v p (r + p + m) (by omega)).hom a) := by
  have := linearDualXEquiv_linearHomComplexParameterReadoutIso_hom_f_apply h
    (((linearHomComplexParameterReadoutIso A L B).inv.f m).hom T) l a φ
  have hT : ((linearHomComplexParameterReadoutIso A L B).hom.f m).hom
      (((linearHomComplexParameterReadoutIso A L B).inv.f m).hom T) = T :=
    Iso.inv_hom_id_apply
      (HomologicalComplex.Hom.isoApp (linearHomComplexParameterReadoutIso A L B) m) T
  rw [hT] at this
  rw [this, smul_smul, Int.units_mul_self, one_smul]

/-- **The readout of a boundary is a Hom differential.** At `ℓ` in `Lʳ` with `d ℓ = 0`, the operator
of the boundary of a functional `w` of degree `m` is the differential `δ` of the operator of `w`, of
degree `r + m`, that is `d_B ∘ T_ℓ - (-1)^(r + m) T_ℓ ∘ d_A`. -/
theorem linearHomComplexParameterReadoutIso_hom_f_d_apply {m r : ℤ}
    (w : (linearDual R ((A ⊗ L) ⊗ linearDual R B)).X m) (l : L.X r)
    (hl : (L.d r (r + 1)).hom l = 0) :
    (((((linearHomComplexParameterReadoutIso A L B).hom.f (m + 1)).hom
        (((linearDual R ((A ⊗ L) ⊗ linearDual R B)).d m (m + 1)).hom w) :
          Cochain L (linearHomComplex R A B) (m + 1)).v r (r + (m + 1)) rfl).hom l :
            Cochain A B (r + (m + 1))) =
      δ (r + m) (r + (m + 1)) (((((linearHomComplexParameterReadoutIso A L B).hom.f m).hom w :
        Cochain L (linearHomComplex R A B) m).v r (r + m) rfl).hom l : Cochain A B (r + m)) := by
  have hcomm := congrArg (fun f => f.hom w)
    ((linearHomComplexParameterReadoutIso A L B).hom.comm m (m + 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
  rw [← hcomm, linearHomComplex_d_hom_apply, δ_v_apply_of_d_eq_zero _ rfl rfl hl,
    linearHomComplex_d_hom_apply]

end TauCeti
