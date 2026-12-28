/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Galois.Basic

/-!
# The action of morphisms of elliptic curves on Tate modules

A morphism `f : W₁ → W₂` of elliptic curves is additive on points, so it induces a `ℤ_ℓ`-linear
map `T_ℓ f : T_ℓ W₁ → T_ℓ W₂` of Tate modules, applying `f` to every level `W₁[ℓ ^ n]`. The
construction is additive and functorial, so the endomorphism ring of `W` acts on `T_ℓ W` through
the ring homomorphism `TauCeti.Isogeny.Hom.tateModuleMapRingHom`.

For curves `W₁` and `W₂` over `F` and an extension `K / F`, the morphisms `f : W₁⁄K → W₂⁄K` need not
commute with the Galois actions on `T_ℓ (W₁⁄K)` and `T_ℓ (W₂⁄K)`; instead the action of an
automorphism `σ` intertwines `T_ℓ f` with `T_ℓ (f^σ)` for the conjugate morphism
(`TauCeti.Isogeny.Hom.tateModuleMap_galoisConj_comp_tateModuleGaloisRepresentation`). In
particular `T_ℓ f` commutes with `σ` whenever `σ` fixes `f`
(`TauCeti.Isogeny.Hom.tateModuleMap_comp_tateModuleGaloisRepresentation`), for instance when `f` is
defined over `F`.

## Main definitions

* `TauCeti.Isogeny.Hom.tateModuleMap`: the `ℤ_ℓ`-linear map of Tate modules induced by a morphism.
* `TauCeti.Isogeny.Hom.tateModuleMapAddHom`: the additive map `f ↦ T_ℓ f`.
* `TauCeti.Isogeny.Hom.tateModuleMapRingHom`: the action of the endomorphism ring on the
  Tate module.

## Main results

* `TauCeti.Isogeny.Hom.tateModuleMap_add` and `TauCeti.Isogeny.Hom.tateModuleMap_comp`: the action
  is additive and functorial.
* `TauCeti.Isogeny.Hom.tateModuleMap_galoisConj_comp_tateModuleGaloisRepresentation`:
  `T_ℓ (f^σ) ∘ σ = σ ∘ T_ℓ f` as maps `T_ℓ (W₁⁄K) → T_ℓ (W₂⁄K)`.
* `TauCeti.Isogeny.Hom.tateModuleMap_comp_tateModuleGaloisRepresentation`: `T_ℓ f ∘ σ = σ ∘ T_ℓ f`
  when `σ` fixes `f`.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.7.
-/

public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Field

variable {K : Type*} [Field K] [DecidableEq K] {W₁ W₂ W₃ : WeierstrassCurve.Affine K}
  [W₁.IsElliptic] [W₂.IsElliptic]

/-- **The map of Tate modules induced by a morphism** of elliptic curves, which applies the
morphism to every level `W₁[ℓ ^ n]`. -/
def tateModuleMap (f : Hom W₁ W₂) : TateModule ℓ W₁.Point →ₗ[ℤ_[ℓ]] TateModule ℓ W₂.Point :=
  TateModule.mapLinearMap f.pointMapHom

@[simp]
theorem tateModuleMap_apply (f : Hom W₁ W₂) (x : TateModule ℓ W₁.Point) :
    f.tateModuleMap ℓ x = TateModule.map f.pointMapHom x :=
  TateModule.mapLinearMap_apply _ x

/-- The `n`-th component of `T_ℓ f x` is the image under `f` of the `n`-th component of `x`. -/
theorem coe_proj_tateModuleMap (f : Hom W₁ W₂) (x : TateModule ℓ W₁.Point) (n : ℕ) :
    (TateModule.proj n (f.tateModuleMap ℓ x) : W₂.Point) = f.pointMap (TateModule.proj n x) := by
  rw [tateModuleMap_apply, TateModule.proj_map, TateModule.levelMap_apply, pointMapHom_apply]

/-- The zero morphism induces the zero map of Tate modules. -/
@[simp]
theorem tateModuleMap_zero : (0 : Hom W₁ W₂).tateModuleMap ℓ = 0 :=
  LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext <| by simp

/-- The identity morphism induces the identity of the Tate module. -/
@[simp]
theorem tateModuleMap_id : (id W₁).tateModuleMap ℓ = LinearMap.id := by
  rw [tateModuleMap, id_pointMapHom, TateModule.mapLinearMap_id]

/-- **The action on Tate modules is additive** in the morphism. -/
@[simp]
theorem tateModuleMap_add (f g : Hom W₁ W₂) :
    (f + g).tateModuleMap ℓ = f.tateModuleMap ℓ + g.tateModuleMap ℓ :=
  LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext <| by simp [add_pointMap]

/-- The action of morphisms on Tate modules, as an additive map `f ↦ T_ℓ f`. -/
def tateModuleMapAddHom :
    Hom W₁ W₂ →+ (TateModule ℓ W₁.Point →ₗ[ℤ_[ℓ]] TateModule ℓ W₂.Point) where
  toFun f := f.tateModuleMap ℓ
  map_zero' := tateModuleMap_zero ℓ
  map_add' f g := tateModuleMap_add ℓ f g

@[simp]
theorem tateModuleMapAddHom_apply (f : Hom W₁ W₂) :
    tateModuleMapAddHom ℓ f = f.tateModuleMap ℓ :=
  (rfl)

/-- The action on Tate modules commutes with negation. -/
@[simp]
theorem tateModuleMap_neg (f : Hom W₁ W₂) : (-f).tateModuleMap ℓ = -f.tateModuleMap ℓ :=
  (tateModuleMapAddHom ℓ).map_neg f

/-- The action on Tate modules commutes with subtraction. -/
@[simp]
theorem tateModuleMap_sub (f g : Hom W₁ W₂) :
    (f - g).tateModuleMap ℓ = f.tateModuleMap ℓ - g.tateModuleMap ℓ :=
  (tateModuleMapAddHom ℓ).map_sub f g

/-- The action on Tate modules commutes with integer multiples. -/
@[simp]
theorem tateModuleMap_zsmul (n : ℤ) (f : Hom W₁ W₂) :
    (n • f).tateModuleMap ℓ = n • f.tateModuleMap ℓ :=
  (tateModuleMapAddHom ℓ).map_zsmul n f

/-- The action on Tate modules commutes with natural multiples. -/
@[simp]
theorem tateModuleMap_nsmul (n : ℕ) (f : Hom W₁ W₂) :
    (n • f).tateModuleMap ℓ = n • f.tateModuleMap ℓ :=
  (tateModuleMapAddHom ℓ).map_nsmul n f

/-- **The action on Tate modules is functorial.** -/
@[simp]
theorem tateModuleMap_comp [W₃.IsElliptic] (g : Hom W₂ W₃) (f : Hom W₁ W₂) :
    (g.comp f).tateModuleMap ℓ = g.tateModuleMap ℓ ∘ₗ f.tateModuleMap ℓ := by
  rw [tateModuleMap, comp_pointMapHom, AddMonoidHom.tateModuleMapLinearMap_comp, tateModuleMap,
    tateModuleMap]

/-- **The action of the endomorphism ring on the Tate module**, `f ↦ T_ℓ f`. -/
def tateModuleMapRingHom (W : WeierstrassCurve.Affine K) [W.IsElliptic] :
    Hom W W →+* Module.End ℤ_[ℓ] (TateModule ℓ W.Point) where
  toFun f := f.tateModuleMap ℓ
  map_zero' := tateModuleMap_zero ℓ
  map_one' := by rw [one_def, tateModuleMap_id, Module.End.one_eq_id]
  map_add' f g := tateModuleMap_add ℓ f g
  map_mul' f g := by rw [mul_def, Module.End.mul_eq_comp, tateModuleMap_comp]

@[simp]
theorem tateModuleMapRingHom_apply (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (f : Hom W W) : tateModuleMapRingHom ℓ W f = f.tateModuleMap ℓ :=
  (rfl)

/-- The action on Tate modules preserves powers of endomorphisms. -/
@[simp]
theorem tateModuleMap_pow (f : Hom W₁ W₁) (n : ℕ) :
    (f ^ n).tateModuleMap ℓ = f.tateModuleMap ℓ ^ n :=
  (tateModuleMapRingHom ℓ W₁).map_pow f n

end Field

section Galois

variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
  (W₁ W₂ : WeierstrassCurve F) [W₁.IsElliptic] [W₂.IsElliptic]

/-- **The Galois actions on Tate modules intertwine a morphism with its conjugate**:
`T_ℓ (f^σ) ∘ σ = σ ∘ T_ℓ f` as maps `T_ℓ (W₁⁄K) → T_ℓ (W₂⁄K)`, for every `F`-automorphism `σ` of
`K`. -/
theorem tateModuleMap_galoisConj_comp_tateModuleGaloisRepresentation
    (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    (f.galoisConj W₁ W₂ σ).tateModuleMap ℓ ∘ₗ W₁.tateModuleGaloisRepresentation ℓ σ =
      W₂.tateModuleGaloisRepresentation ℓ σ ∘ₗ f.tateModuleMap ℓ :=
  LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext <| by
    simp only [LinearMap.comp_apply, coe_proj_tateModuleMap,
      coe_proj_tateModuleGaloisRepresentation, pointMap_galoisConj]

/-- **A morphism fixed by an automorphism commutes with it on Tate modules**: if `f^σ = f`, then
`T_ℓ f ∘ σ = σ ∘ T_ℓ f` as maps `T_ℓ (W₁⁄K) → T_ℓ (W₂⁄K)`. -/
theorem tateModuleMap_comp_tateModuleGaloisRepresentation
    {f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine} {σ : K ≃ₐ[F] K} (hf : f.galoisConj W₁ W₂ σ = f) :
    f.tateModuleMap ℓ ∘ₗ W₁.tateModuleGaloisRepresentation ℓ σ =
      W₂.tateModuleGaloisRepresentation ℓ σ ∘ₗ f.tateModuleMap ℓ := by
  rw [← tateModuleMap_galoisConj_comp_tateModuleGaloisRepresentation, hf]

/-- **An endomorphism fixed by an automorphism commutes with it on the Tate module**: if `f^σ = f`,
then `T_ℓ f` and the action of `σ` commute in the endomorphism ring of `T_ℓ (W⁄K)`. -/
theorem commute_tateModuleMap_tateModuleGaloisRepresentation (W : WeierstrassCurve F)
    [W.IsElliptic] {f : Hom (W⁄K).toAffine (W⁄K).toAffine} {σ : K ≃ₐ[F] K}
    (hf : f.galoisConj W W σ = f) :
    Commute (f.tateModuleMap ℓ) (W.tateModuleGaloisRepresentation ℓ σ) := by
  rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    tateModuleMap_comp_tateModuleGaloisRepresentation ℓ W W hf]

end Galois

end TauCeti.Isogeny.Hom

end
