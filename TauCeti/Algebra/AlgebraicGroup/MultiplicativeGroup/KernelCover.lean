/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.RootsOfUnity
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.NoncommCoprod
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel.Iso
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Product
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# The kernel of a character and a central cocharacter

Let `G` be an affine group scheme over a commutative ring `R`, let `χ : G → 𝔾_m` be a character and
`s : 𝔾_m → G` a central cocharacter, and suppose that `χ(s(c)) = cⁿ` with `n ≠ 0`. Then `s` maps
`μ_n` to `ker χ`, and `(c, k) ↦ s(c) k` is a homomorphism `𝔾_m × ker χ → G` with
`χ(s(c) k) = cⁿ`. The pair `(c, k)` is determined by `c` and `g = s(c) k`, and the possible `c` are
the `n`-th roots of `χ(g)`. So `𝔾_m × ker χ` is the cover of `G` which adjoins an `n`-th root of
`χ`:

```text
O(G)[X]/(Xⁿ - χ) ≃ O(𝔾_m × ker χ),
```

which is free of rank `n` over `O(G)`. Hence multiplication is a central isogeny, and there is a
short exact sequence `1 → μ_n → 𝔾_m × ker χ → G → 1` in which `μ_n` is embedded by
`ζ ↦ (ζ⁻¹, s(ζ))`. No condition on `G`, on `R` or on `n` besides `n ≠ 0` is needed; in particular
`n` need not be invertible in `R`.

If in addition `s` is an isomorphism of `𝔾_m` onto the kernel of a homomorphism `ρ : G → L`, then
the kernel of the restriction of `ρ` to `ker χ` is `μ_n`.

## Main definitions

* `TauCeti.MultiplicativeGroup.rootsOfUnityToKernel`: the coordinate morphism of `s : μ_n → ker χ`.
* `TauCeti.MultiplicativeGroup.kernelCover`: the coordinate morphism of `𝔾_m × ker χ → G`.
* `TauCeti.MultiplicativeGroup.kernelCoverEquiv`: the isomorphism
  `O(G)[X]/(Xⁿ - χ) ≃ O(𝔾_m × ker χ)`.
* `TauCeti.MultiplicativeGroup.kernelAntidiagonal`: the coordinate morphism of
  `μ_n → 𝔾_m × ker χ`, `ζ ↦ (ζ⁻¹, s(ζ))`.
* `TauCeti.MultiplicativeGroup.rootsOfUnityIsoKernel`,
  `TauCeti.MultiplicativeGroup.rootsOfUnityIsoKernelSpec`: the isomorphism of `μ_n` with the kernel
  of the restriction of `ρ` to `ker χ`, in coordinates and as group schemes.

## Main results

* `TauCeti.MultiplicativeGroup.mapDomain_pointsHom_eq_pow` and
  `TauCeti.MultiplicativeGroup.apply_apply_T_of_mapDomain_pointsHom_eq_pow`: the condition
  `χ(s(c)) = cⁿ` on points is the condition `χ(s(T)) = Tⁿ` in coordinates.
* `TauCeti.MultiplicativeGroup.finite_kernelCover`,
  `TauCeti.MultiplicativeGroup.faithfullyFlat_kernelCover` and
  `TauCeti.MultiplicativeGroup.finitePresentation_kernelCover`.
* `TauCeti.MultiplicativeGroup.isCentralIsogeny_kernelCover`: `𝔾_m × ker χ → G` is a central
  isogeny.
* `TauCeti.MultiplicativeGroup.isShortExact_kernelCover`: the short exact sequence
  `1 → μ_n → 𝔾_m × ker χ → G → 1`.
* `TauCeti.MultiplicativeGroup.isIso_kernelFppfQuotientHom_kernelCover`: `G` is the fppf quotient
  of `𝔾_m × ker χ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 5, for the isomorphism theorems.
* B. Conrad, *Reductive group schemes*, Appendix C, §C.4, for the spin group as the kernel of the
  spinor norm on the special Clifford group, which is the case `n = 2`.

The description of the cover, by lifting the universal point of `G` over `O(G)[X]/(Xⁿ - χ)`, and the
deduction of finiteness, faithful flatness and finite presentation from it generalize the argument
for the similitudes of a constant form. That case is recovered in
`TauCeti.ConstantFormSimilitude.adjoinSqrtMultiplierEquiv` and
`TauCeti.ConstantFormSimilitude.isCentralIsogeny_scalarMulMap`.
-/

public section

open CategoryTheory TensorProduct WithConv LaurentPolynomial
open scoped LaurentPolynomial

namespace TauCeti.MultiplicativeGroup

open TauCeti.CommHopfAlgCat _root_.CommHopfAlgCat

universe u w

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R}
  (χ : _root_.CommHopfAlgCat.of R R[T;T⁻¹] ⟶ H) (s : H ⟶ _root_.CommHopfAlgCat.of R R[T;T⁻¹])
  {n : ℕ} (h : s.hom (χ.hom (T 1)) = (T n : R[T;T⁻¹]))

/-! ### The roots of unity in the kernel of the character -/

section RootsOfUnity

include h in
/-- If `χ(s(T)) = Tⁿ` in coordinates, then `χ(s(c)) = cⁿ` for the units `c` of every algebra. -/
theorem mapDomain_pointsHom_eq_pow {A : Type*} [CommRing A] [Algebra R A] (c : Aˣ) :
    BialgHom.mapDomain χ.hom (Cocharacter.pointsHom A s.hom c) =
      (pointsMulEquiv (R := R)).symm (c ^ n) := by
  rw [MulEquiv.eq_symm_apply]
  refine Units.ext ?_
  rw [← ofConv_T_one, BialgHom.mapDomain_apply_apply, Cocharacter.pointsHom_apply,
    BialgHom.mapDomain_apply_apply, ofConv_toConv, h, laurentEval_T, zpow_natCast]

/-- If `χ(s(c)) = cⁿ` for the units `c` of every algebra, then `χ(s(T)) = Tⁿ` in coordinates. This
is the converse of `mapDomain_pointsHom_eq_pow`, and algebras in the universe of `R` are enough. -/
theorem apply_apply_T_of_mapDomain_pointsHom_eq_pow
    (hpow : ∀ (A : Type u) [CommRing A] [Algebra R A] (c : Aˣ),
      BialgHom.mapDomain χ.hom (Cocharacter.pointsHom A s.hom c) =
        (pointsMulEquiv (R := R)).symm (c ^ n)) :
    s.hom (χ.hom (T 1)) = (T n : R[T;T⁻¹]) := by
  -- Evaluate at the universal unit `T`, which is the identity point of `𝔾_m`.
  have key := congrArg (fun y ↦ y.ofConv (T 1))
    (hpow R[T;T⁻¹] (pointsMulEquiv (toConv (AlgHom.id R R[T;T⁻¹]))))
  rw [Cocharacter.pointsHom_pointsMulEquiv, BialgHom.mapDomain_apply_apply,
    BialgHom.mapDomain_apply_apply, ofConv_toConv, AlgHom.id_apply, ofConv_T_one,
    MulEquiv.apply_symm_apply, Units.val_pow_eq_pow_val, ← ofConv_T_one, ofConv_toConv,
    AlgHom.id_apply, T_pow, mul_one] at key
  exact key

include h in
/-- The value `s(c)` lies in the kernel of `χ` exactly when `cⁿ = 1`. -/
theorem mapDomain_pointsHom_eq_one_iff {A : Type*} [CommRing A] [Algebra R A] (c : Aˣ) :
    BialgHom.mapDomain χ.hom (Cocharacter.pointsHom A s.hom c) = 1 ↔ c ∈ rootsOfUnity n A := by
  rw [mapDomain_pointsHom_eq_pow χ s h, map_eq_one_iff _ (MulEquiv.injective _), mem_rootsOfUnity]

include h in
private theorem kernelHopfIdeal_toIdeal_le_ker_restrictToRootsOfUnityGroup :
    (kernelHopfIdeal χ).toIdeal ≤
      RingHom.ker (_root_.CommHopfAlgCat.ofHom
        (s.hom.restrictToRootsOfUnityGroup n)).hom.toAlgHom.toRingHom := by
  rw [_root_.CommHopfAlgCat.hom_ofHom]
  -- the restriction is the value of `s` at the tautological `n`-th root of unity
  have key := (mapDomain_pointsHom_eq_one_iff χ s h
    ((MonoidAlgebra.of R (Multiplicative (ZMod n))).toHomUnits (RootsOfUnityGroup.generator n))).mpr
      (by rw [mem_rootsOfUnity, ← map_pow, RootsOfUnityGroup.generator_pow_eq_one, map_one])
  rw [← BialgHom.toConv_restrictToRootsOfUnityGroup, BialgHom.mapDomain_apply] at key
  have := (mapPointsFunctor_app_eq_one_iff χ
    (CommAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod n)))) _).mp key
  rwa [mem_quotientPointsSubgroup_iff_toIdeal_le_ker] at this

/-- **The coordinate morphism of `s : μ_n → ker χ`**, for a character `χ` and a cocharacter `s` with
`χ(s(c)) = cⁿ`. -/
noncomputable def rootsOfUnityToKernel :
    _root_.CommHopfAlgCat.quotient H (kernelHopfIdeal χ) ⟶
      _root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod n))) :=
  liftQuotient _ _ (kernelHopfIdeal_toIdeal_le_ker_restrictToRootsOfUnityGroup χ s h)

/-- Composed with the inclusion of `ker χ`, the homomorphism `μ_n → ker χ` is the restriction of `s`
to `μ_n`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_rootsOfUnityToKernel :
    mkQuotient H (kernelHopfIdeal χ) ≫ rootsOfUnityToKernel χ s h =
      _root_.CommHopfAlgCat.ofHom (s.hom.restrictToRootsOfUnityGroup n) :=
  mkQuotient_comp_liftQuotient _ _ _

/-- **The homomorphism `μ_n → ker χ` on points** is `s`. -/
@[simp↓] -- Apply before `BialgHom.mapDomain_apply` unfolds the left side.
theorem mapDomain_mkQuotient_mapDomain_rootsOfUnityToKernel {A : Type*} [CommRing A] [Algebra R A]
    (ζ : rootsOfUnity n A) :
    BialgHom.mapDomain (mkQuotient H (kernelHopfIdeal χ)).hom
        (BialgHom.mapDomain (rootsOfUnityToKernel χ s h).hom
          ((RootsOfUnityGroup.pointsMulEquiv n).symm ζ)) =
      Cocharacter.pointsHom A s.hom ζ := by
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp,
    mkQuotient_comp_rootsOfUnityToKernel, _root_.CommHopfAlgCat.hom_ofHom,
    BialgHom.mapDomain_restrictToRootsOfUnityGroup]

end RootsOfUnity

/-! ### The kernel of a homomorphism whose kernel is the image of the cocharacter -/

section Restriction

variable {L : _root_.CommHopfAlgCat.{u} R} (ρ : L ⟶ H)
  (hs : ∀ (A : Type u) [CommRing A] [Algebra R A],
    Function.Injective (Cocharacter.pointsHom A s.hom))
  (hρ : ∀ (A : Type u) [CommRing A] [Algebra R A] (y : WithConv (H →ₐ[R] A)),
    BialgHom.mapDomain ρ.hom y = 1 ↔ ∃ c, Cocharacter.pointsHom A s.hom c = y)

include hs in
private theorem mapDomain_rootsOfUnityToKernel_injective (A : Type u) [CommRing A] [Algebra R A] :
    Function.Injective (BialgHom.mapDomain (A := A) (rootsOfUnityToKernel χ s h).hom) := by
  refine (EquivLike.injective_comp (RootsOfUnityGroup.pointsMulEquiv (R := R) (A := A) n).symm
    _).mp fun ζ ζ' hζ ↦ Subtype.ext (hs A ?_)
  rw [← mapDomain_mkQuotient_mapDomain_rootsOfUnityToKernel χ s h,
    ← mapDomain_mkQuotient_mapDomain_rootsOfUnityToKernel χ s h]
  exact congrArg _ hζ

/-- **The points of `ker χ` which are values of `s`** are the values of `s` at the `n`-th roots of
unity. -/
theorem mem_range_mapDomain_rootsOfUnityToKernel_iff {A : Type w} [CommRing A] [Algebra R A]
    (y : WithConv (_root_.CommHopfAlgCat.quotient H (kernelHopfIdeal χ) →ₐ[R] A)) :
    y ∈ Set.range (BialgHom.mapDomain (A := A) (rootsOfUnityToKernel χ s h).hom) ↔
      ∃ c, Cocharacter.pointsHom A s.hom c =
        BialgHom.mapDomain (mkQuotient H (kernelHopfIdeal χ)).hom y := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨ζ, rfl⟩ := (RootsOfUnityGroup.pointsMulEquiv n).symm.surjective z
    exact ⟨ζ, (mapDomain_mkQuotient_mapDomain_rootsOfUnityToKernel χ s h ζ).symm⟩
  · rintro ⟨c, hc⟩
    have hc' : c ∈ rootsOfUnity n A := by
      rw [← mapDomain_pointsHom_eq_one_iff χ s h, hc]
      exact mapDomain_mapDomain_mkQuotient_kernelHopfIdeal_eq_one χ y
    refine ⟨(RootsOfUnityGroup.pointsMulEquiv n).symm ⟨c, hc'⟩,
      BialgHom.mapDomain_injective_of_surjective _ (mkQuotient_surjective H _) ?_⟩
    rw [mapDomain_mkQuotient_mapDomain_rootsOfUnityToKernel, hc]

include hs in
/-- **If `s : 𝔾_m → G` is an isomorphism, then so is `s : μ_n → ker χ`.** -/
theorem isIso_rootsOfUnityToKernel
    (hsurj : ∀ (A : Type u) [CommRing A] [Algebra R A],
      Function.Surjective (Cocharacter.pointsHom A s.hom)) :
    IsIso (rootsOfUnityToKernel χ s h) :=
  isIso_of_bijective_points _ fun A _ _ ↦ by
    simp only [← BialgHom.mapDomain_apply]
    exact ⟨mapDomain_rootsOfUnityToKernel_injective χ s h hs A, fun y ↦
      (mem_range_mapDomain_rootsOfUnityToKernel_iff χ s h y).mpr (hsurj A _)⟩

include hρ in
private theorem mapDomain_comp_mkQuotient_eq_one_iff (A : Type u) [CommRing A] [Algebra R A]
    (y : WithConv (_root_.CommHopfAlgCat.quotient H (kernelHopfIdeal χ) →ₐ[R] A)) :
    BialgHom.mapDomain (ρ ≫ mkQuotient H (kernelHopfIdeal χ)).hom y = 1 ↔
      y ∈ Set.range (BialgHom.mapDomain (A := A) (rootsOfUnityToKernel χ s h).hom) := by
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply, hρ,
    mem_range_mapDomain_rootsOfUnityToKernel_iff]

/-- **The kernel of a restricted homomorphism is `μ_n`.** Suppose that the cocharacter `s` is
injective on points, with image the kernel of `ρ : G → L`, and that `χ(s(c)) = cⁿ`. Then
`s : μ_n → ker χ` is an isomorphism of `μ_n` onto the kernel of the restriction of `ρ` to `ker χ`.
This is the isomorphism of coordinate Hopf algebras. -/
noncomputable def rootsOfUnityIsoKernel :
    _root_.CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.quotient H (kernelHopfIdeal χ))
        (kernelHopfIdeal (ρ ≫ mkQuotient H (kernelHopfIdeal χ))) ≅
      _root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod n))) :=
  kernelIsoOfPoints _ (rootsOfUnityToKernel χ s h)
    (mapDomain_comp_mkQuotient_eq_one_iff χ s h ρ hρ)
    (mapDomain_rootsOfUnityToKernel_injective χ s h hs)

/-- The isomorphism of `μ_n` with the kernel is compatible with the maps to `ker χ`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_rootsOfUnityIsoKernel_hom :
    mkQuotient _ (kernelHopfIdeal (ρ ≫ mkQuotient H (kernelHopfIdeal χ))) ≫
        (rootsOfUnityIsoKernel χ s h ρ hs hρ).hom =
      rootsOfUnityToKernel χ s h :=
  mkQuotient_comp_kernelIsoOfPoints_hom _ _ _ _

/-- **The kernel of a restricted homomorphism is `μ_n`**, as group schemes: the isomorphism of `μ_n`
with the kernel of the restriction of `ρ` to `ker χ`. -/
noncomputable def rootsOfUnityIsoKernelSpec :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod n))))) ≅
      kernelSpec (ρ ≫ mkQuotient H (kernelHopfIdeal χ)) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (rootsOfUnityIsoKernel χ s h ρ hs hρ).op

/-- **The isomorphism of `μ_n` with the kernel, followed by the inclusion into `ker χ`**, is the
homomorphism `s : μ_n → ker χ`. -/
@[reassoc (attr := simp)]
theorem rootsOfUnityIsoKernelSpec_hom_comp_kernelSpecι :
    (rootsOfUnityIsoKernelSpec χ s h ρ hs hρ).hom ≫
        kernelSpecι (ρ ≫ mkQuotient H (kernelHopfIdeal χ)) =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (rootsOfUnityToKernel χ s h).op := by
  rw [rootsOfUnityIsoKernelSpec, Functor.mapIso_hom, Iso.op_hom, kernelSpecι_def,
    quotientSpecι_def, ← Functor.map_comp, ← op_comp, mkQuotient_comp_rootsOfUnityIsoKernel_hom]

end Restriction

/-! ### Multiplication `𝔾_m × ker χ → G` -/

section Cover

variable (hc : HopfAlgebra.IsCentralPoint (toConv s.hom.toAlgHom))

/-- **The coordinate morphism of `𝔾_m × ker χ → G`, `(c, k) ↦ s(c) k`**, for a character `χ` and a
central cocharacter `s`. -/
noncomputable def kernelCover :
    H ⟶ _root_.CommHopfAlgCat.of R
      (R[T;T⁻¹] ⊗[R] _root_.CommHopfAlgCat.quotient H (kernelHopfIdeal χ)) :=
  noncommCoprod s (mkQuotient H (kernelHopfIdeal χ)) hc

/-- The homomorphism `𝔾_m × ker χ → G` is the product of `s` and the inclusion of `ker χ`. -/
theorem kernelCover_def :
    kernelCover χ s hc = noncommCoprod s (mkQuotient H (kernelHopfIdeal χ)) hc :=
  (rfl)

/-- **The homomorphism `𝔾_m × ker χ → G` on points** is `(c, k) ↦ s(c) k`. -/
theorem mapDomain_kernelCover {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (R[T;T⁻¹] ⊗[R] _root_.CommHopfAlgCat.quotient H (kernelHopfIdeal χ) →ₐ[R] A)) :
    BialgHom.mapDomain (kernelCover χ s hc).hom x =
      Cocharacter.pointsHom A s.hom (pointsMulEquiv (AffineGroup.Product.pointsMulEquiv x).1) *
        BialgHom.mapDomain (mkQuotient H (kernelHopfIdeal χ)).hom
          (AffineGroup.Product.pointsMulEquiv x).2 := by
  rw [kernelCover_def, mapDomain_noncommCoprod, Cocharacter.pointsHom_pointsMulEquiv]

include h in
/-- **The value of `χ` on `s(c) k` is `cⁿ`**, for `k` in the kernel of `χ`. -/
theorem mapDomain_mapDomain_kernelCover {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (R[T;T⁻¹] ⊗[R] _root_.CommHopfAlgCat.quotient H (kernelHopfIdeal χ) →ₐ[R] A)) :
    BialgHom.mapDomain χ.hom (BialgHom.mapDomain (kernelCover χ s hc).hom x) =
      (AffineGroup.Product.pointsMulEquiv x).1 ^ n := by
  rw [mapDomain_kernelCover, map_mul, mapDomain_pointsHom_eq_pow χ s h, map_pow,
    MulEquiv.symm_apply_apply, mul_eq_left]
  exact mapDomain_mapDomain_mkQuotient_kernelHopfIdeal_eq_one χ _

/-- A point `(c, k)` of `𝔾_m × ker χ` is determined by `c` and `s(c) k`. -/
theorem eq_of_mapDomain_kernelCover_eq {A : Type w} [CommRing A] [Algebra R A]
    {x y : WithConv (R[T;T⁻¹] ⊗[R]
      _root_.CommHopfAlgCat.quotient H (kernelHopfIdeal χ) →ₐ[R] A)}
    (h₁ : (AffineGroup.Product.pointsMulEquiv x).1 = (AffineGroup.Product.pointsMulEquiv y).1)
    (h₂ : BialgHom.mapDomain (kernelCover χ s hc).hom x =
      BialgHom.mapDomain (kernelCover χ s hc).hom y) : x = y := by
  refine AffineGroup.Product.pointsMulEquiv.injective (Prod.ext h₁ ?_)
  rw [mapDomain_kernelCover, mapDomain_kernelCover, h₁, mul_right_inj] at h₂
  exact BialgHom.mapDomain_injective_of_surjective _ (mkQuotient_surjective H _) h₂

include h in
/-- **The points of `G` in the image of `𝔾_m × ker χ`** are those at which `χ` has an `n`-th root:
if `χ(g) = cⁿ` then `g = s(c) k` with `k` in the kernel of `χ`. -/
theorem exists_mapDomain_kernelCover_eq {A : Type w} [CommRing A] [Algebra R A]
    (g : WithConv (H →ₐ[R] A)) (c : WithConv (R[T;T⁻¹] →ₐ[R] A))
    (hg : BialgHom.mapDomain χ.hom g = c ^ n) :
    ∃ x, (AffineGroup.Product.pointsMulEquiv x).1 = c ∧
      BialgHom.mapDomain (kernelCover χ s hc).hom x = g := by
  set a := Cocharacter.pointsHom A s.hom (pointsMulEquiv c)
  have hk : BialgHom.mapDomain χ.hom (a⁻¹ * g) = 1 := by
    rw [map_mul, map_inv, hg, mapDomain_pointsHom_eq_pow χ s h, map_pow, MulEquiv.symm_apply_apply,
      inv_mul_cancel]
  rw [BialgHom.mapDomain_apply] at hk
  have hk' := (mapPointsFunctor_app_eq_one_iff χ (CommAlgCat.of R A) _).mp hk
  rw [← SetLike.mem_coe, ← _root_.CommHopfAlgCat.range_mapDomain_mkQuotient] at hk'
  obtain ⟨k, hk'⟩ := hk'
  refine ⟨AffineGroup.Product.pointsMulEquiv.symm (c, k), by rw [MulEquiv.apply_symm_apply], ?_⟩
  rw [mapDomain_kernelCover, MulEquiv.apply_symm_apply, hk', mul_inv_cancel_left]

/-! ### The cover adjoins a root of the character -/

include h in
private theorem ofConv_kernelCover_apply_T {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (R[T;T⁻¹] ⊗[R] _root_.CommHopfAlgCat.quotient H (kernelHopfIdeal χ) →ₐ[R] A)) :
    x.ofConv ((kernelCover χ s hc).hom (χ.hom (T 1))) =
      x.ofConv ((T 1 : R[T;T⁻¹]) ⊗ₜ[R] 1) ^ n := by
  have key := congrArg pointsMulEquiv (mapDomain_mapDomain_kernelCover χ s h hc x)
  rwa [map_pow, Units.ext_iff, Units.val_pow_eq_pow_val, val_pointsMulEquiv_fst_pointsMulEquiv,
    ← ofConv_T_one, BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply] at key

include h in
/-- In coordinates, `𝔾_m × ker χ → G` pulls `χ` back to the `n`-th power of the coordinate of
`𝔾_m`. -/
theorem kernelCover_apply_T :
    (kernelCover χ s hc).hom (χ.hom (T 1)) = ((T 1 : R[T;T⁻¹]) ⊗ₜ[R] 1) ^ n :=
  ofConv_kernelCover_apply_T χ s h hc (toConv (AlgHom.id R _))

open Polynomial in
/-- The homomorphism `O(G)[X]/(Xⁿ - χ) → O(𝔾_m × ker χ)` which is the coordinate morphism of
multiplication on `O(G)` and sends `X` to the coordinate of `𝔾_m`. -/
private noncomputable def kernelCoverHom :
    AdjoinRoot (X ^ n - Polynomial.C (χ.hom (T 1)) : H[X]) →ₐ[R]
      R[T;T⁻¹] ⊗[R] _root_.CommHopfAlgCat.quotient H (kernelHopfIdeal χ) :=
  AdjoinRoot.liftAlgHom _ ((kernelCover χ s hc).hom : H →ₐ[R] _) ((T 1 : R[T;T⁻¹]) ⊗ₜ[R] 1) <| by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    exact sub_eq_zero.mpr (kernelCover_apply_T χ s h hc).symm

private theorem kernelCoverHom_of (x : H) :
    kernelCoverHom χ s h hc (AdjoinRoot.of _ x) = (kernelCover χ s hc).hom x := by
  rw [kernelCoverHom]
  exact AdjoinRoot.liftAlgHom_of _ _ _ _ x

private theorem kernelCoverHom_root :
    kernelCoverHom χ s h hc (AdjoinRoot.root _) = (T 1 : R[T;T⁻¹]) ⊗ₜ[R] 1 := by
  rw [kernelCoverHom]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

variable (hn : n ≠ 0)

open Polynomial in
include h hn in
/-- The universal point of `G` lifts to `𝔾_m × ker χ` once an `n`-th root of `χ` is adjoined. -/
private theorem exists_kernelCover_section :
    ∃ z : R[T;T⁻¹] ⊗[R] _root_.CommHopfAlgCat.quotient H (kernelHopfIdeal χ) →ₐ[R]
        AdjoinRoot (X ^ n - Polynomial.C (χ.hom (T 1)) : H[X]),
      z.comp ((kernelCover χ s hc).hom : H →ₐ[R] _) = IsScalarTower.toAlgHom R H _ ∧
        z ((T 1 : R[T;T⁻¹]) ⊗ₜ[R] 1) = AdjoinRoot.root _ := by
  set P : H[X] := X ^ n - Polynomial.C (χ.hom (T 1))
  let g : WithConv (H →ₐ[R] AdjoinRoot P) := toConv (IsScalarTower.toAlgHom R H _)
  -- The root of `Xⁿ - χ` is a unit, because its `n`-th power is a value of `χ`.
  have hroot : AdjoinRoot.root P ^ n =
      (pointsMulEquiv (BialgHom.mapDomain χ.hom g) : (AdjoinRoot P)ˣ) := by
    rw [← ofConv_T_one, BialgHom.mapDomain_apply_apply]
    exact AdjoinRoot.root_X_pow_sub_C_pow n _
  have hunit : IsUnit (AdjoinRoot.root P) := (isUnit_pow_iff hn).1 (hroot ▸ Units.isUnit _)
  obtain ⟨z, hz, hzg⟩ := exists_mapDomain_kernelCover_eq χ s h hc g
    (pointsMulEquiv.symm hunit.unit) <| pointsMulEquiv.injective <| by
      rw [map_pow, MulEquiv.apply_symm_apply]
      exact Units.ext (by rw [← hroot, Units.val_pow_eq_pow_val, IsUnit.unit_spec])
  refine ⟨z.ofConv, ?_, ?_⟩
  · rw [BialgHom.mapDomain_apply] at hzg
    exact toConv_injective hzg
  · rw [← val_pointsMulEquiv_fst_pointsMulEquiv, hz, MulEquiv.apply_symm_apply, IsUnit.unit_spec]

include hn in
private theorem bijective_kernelCoverHom : Function.Bijective (kernelCoverHom χ s h hc) := by
  obtain ⟨z, hz, hzT⟩ := exists_kernelCover_section χ s h hc hn
  have hzf : z.comp (kernelCoverHom χ s h hc) = AlgHom.id R _ := by
    refine AdjoinRoot.algHom_ext' (AlgHom.ext fun x ↦ ?_) ?_
    · rw [AlgHom.id_comp, AlgHom.comp_apply, AlgHom.comp_apply, AdjoinRoot.coe_ofAlgHom,
        kernelCoverHom_of]
      exact DFunLike.congr_fun hz x
    · rw [AlgHom.comp_apply, kernelCoverHom_root, hzT, AlgHom.id_apply]
  have hfz : (kernelCoverHom χ s h hc).comp z = AlgHom.id R _ := by
    -- A point of `𝔾_m × ker χ` is determined by its first component and its image in `G`.
    refine toConv_injective (eq_of_mapDomain_kernelCover_eq χ s hc
      (pointsMulEquiv.injective (Units.ext ?_)) (ofConv_injective (AlgHom.ext fun x ↦ ?_)))
    · rw [val_pointsMulEquiv_fst_pointsMulEquiv, val_pointsMulEquiv_fst_pointsMulEquiv,
        ofConv_toConv, ofConv_toConv, AlgHom.comp_apply, hzT, kernelCoverHom_root, AlgHom.id_apply]
    · rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply, ofConv_toConv,
        ofConv_toConv, AlgHom.comp_apply, AlgHom.id_apply]
      exact (congrArg (kernelCoverHom χ s h hc) (DFunLike.congr_fun hz x)).trans
        (kernelCoverHom_of χ s h hc x)
  exact Function.bijective_iff_has_inverse.mpr
    ⟨z, DFunLike.congr_fun hzf, DFunLike.congr_fun hfz⟩

open Polynomial in
/-- **`𝔾_m × ker χ` adjoins an `n`-th root of `χ` to `G`**: the isomorphism
`O(G)[X]/(Xⁿ - χ) ≃ O(𝔾_m × ker χ)`, which sends `X` to the coordinate of `𝔾_m`. -/
noncomputable def kernelCoverEquiv :
    AdjoinRoot (X ^ n - Polynomial.C (χ.hom (T 1)) : H[X]) ≃ₐ[R]
      R[T;T⁻¹] ⊗[R] _root_.CommHopfAlgCat.quotient H (kernelHopfIdeal χ) :=
  AlgEquiv.ofBijective (kernelCoverHom χ s h hc) (bijective_kernelCoverHom χ s h hc hn)

/-- On `O(G)`, the isomorphism `kernelCoverEquiv` is the coordinate morphism of
`𝔾_m × ker χ → G`. -/
@[simp]
theorem kernelCoverEquiv_of (x : H) :
    kernelCoverEquiv χ s h hc hn (AdjoinRoot.of _ x) = (kernelCover χ s hc).hom x := by
  rw [kernelCoverEquiv, AlgEquiv.ofBijective_apply, kernelCoverHom_of]

/-- The isomorphism `kernelCoverEquiv` sends the adjoined root to the coordinate of `𝔾_m`. -/
@[simp]
theorem kernelCoverEquiv_root :
    kernelCoverEquiv χ s h hc hn (AdjoinRoot.root _) = (T 1 : R[T;T⁻¹]) ⊗ₜ[R] 1 := by
  rw [kernelCoverEquiv, AlgEquiv.ofBijective_apply, kernelCoverHom_root]

/-! ### The cover is a central isogeny -/

private theorem toRingHom_kernelCover :
    (kernelCover χ s hc).hom.toAlgHom.toRingHom =
      (kernelCoverEquiv χ s h hc hn).toAlgHom.toRingHom.comp (algebraMap H _) :=
  RingHom.ext fun x ↦ (kernelCoverEquiv_of χ s h hc hn x).symm

include h hn in
/-- **`𝔾_m × ker χ → G` is finite.** -/
theorem finite_kernelCover : (kernelCover χ s hc).hom.toAlgHom.Finite := by
  have := (Polynomial.monic_X_pow_sub_C (χ.hom (T 1)) hn).finite_adjoinRoot
  -- Finiteness of an algebra homomorphism is that of its underlying ring homomorphism.
  change (kernelCover χ s hc).hom.toAlgHom.toRingHom.Finite
  rw [toRingHom_kernelCover χ s h hc hn]
  exact (RingHom.Finite.of_surjective _ (kernelCoverEquiv χ s h hc hn).surjective).comp
    (RingHom.finite_algebraMap.2 inferInstance)

include h hn in
/-- **`𝔾_m × ker χ → G` is faithfully flat.** -/
theorem faithfullyFlat_kernelCover :
    (kernelCover χ s hc).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  have hbij := (kernelCoverEquiv χ s h hc hn).bijective
  rw [toRingHom_kernelCover χ s h hc hn]
  obtain _ | _ := subsingleton_or_nontrivial H
  · -- Over the zero ring every algebra is zero, and the composite is bijective.
    have := Module.subsingleton H (AdjoinRoot
      (.X ^ n - .C (χ.hom (T 1)) : Polynomial H))
    have := hbij.surjective.subsingleton
    exact .of_bijective ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have : NeZero n := ⟨hn⟩
  -- A nonzero free module is faithfully flat.
  have : Module.FaithfullyFlat H (AdjoinRoot (.X ^ n - .C (χ.hom (T 1)) : Polynomial H)) :=
    .of_linearEquiv _ _ (AdjoinRoot.basisXPowSubC n (χ.hom (T 1))).repr
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _
    (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance) (.of_bijective hbij)

include h hn in
/-- **`𝔾_m × ker χ → G` is of finite presentation.** -/
theorem finitePresentation_kernelCover :
    (kernelCover χ s hc).hom.toAlgHom.toRingHom.FinitePresentation := by
  rw [toRingHom_kernelCover χ s h hc hn]
  exact RingHom.FinitePresentation.comp (.of_bijective (kernelCoverEquiv χ s h hc hn).bijective)
    (RingHom.finitePresentation_algebraMap.2 inferInstance)

/-- **The kernel of `𝔾_m × ker χ → G` is central.** -/
theorem isCentral_kernelHopfIdeal_kernelCover :
    (kernelHopfIdeal (kernelCover χ s hc)).IsCentral := by
  rw [kernelCover_def]
  exact isCentral_kernelHopfIdeal_noncommCoprod s _ hc (mkQuotient_surjective H _)

include h hn in
/-- **`𝔾_m × ker χ → G` is a central isogeny**, over every commutative ring. -/
theorem isCentralIsogeny_kernelCover : IsCentralIsogeny (kernelCover χ s hc) :=
  (isCentralIsogeny_iff _).mpr ⟨finite_kernelCover χ s h hc hn,
    faithfullyFlat_kernelCover χ s h hc hn, isCentral_kernelHopfIdeal_kernelCover χ s hc⟩

include h hn in
/-- **`G` is the fppf quotient of `𝔾_m × ker χ`** by the kernel of multiplication: the comparison
from the quotient to `G` is an isomorphism of group objects in fppf sheaves. -/
theorem isIso_kernelFppfQuotientHom_kernelCover :
    IsIso (kernelFppfQuotientHom (kernelCover χ s hc)) :=
  isIso_kernelFppfQuotientHom _ (faithfullyFlat_kernelCover χ s h hc hn)
    (finitePresentation_kernelCover χ s h hc hn)

/-! ### The short exact sequence -/

/-- **The coordinate morphism of the antidiagonal embedding `μ_n → 𝔾_m × ker χ`**,
`ζ ↦ (ζ⁻¹, s(ζ))`. -/
noncomputable def kernelAntidiagonal :
    _root_.CommHopfAlgCat.of R
        (R[T;T⁻¹] ⊗[R] _root_.CommHopfAlgCat.quotient H (kernelHopfIdeal χ)) ⟶
      _root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod n))) :=
  _root_.CommHopfAlgCat.tensorProductDesc
    (H := _root_.CommHopfAlgCat.of R R[T;T⁻¹])
    (_root_.CommHopfAlgCat.ofHom
      ((BialgHom.id R R[T;T⁻¹]).oppositeCocharacter.restrictToRootsOfUnityGroup n))
    (rootsOfUnityToKernel χ s h)

/-- The antidiagonal embedding has components `ζ ↦ ζ⁻¹` and `s : μ_n → ker χ`. -/
theorem kernelAntidiagonal_def :
    kernelAntidiagonal χ s h =
      _root_.CommHopfAlgCat.tensorProductDesc
        (H := _root_.CommHopfAlgCat.of R R[T;T⁻¹])
        (_root_.CommHopfAlgCat.ofHom
          ((BialgHom.id R R[T;T⁻¹]).oppositeCocharacter.restrictToRootsOfUnityGroup n))
        (rootsOfUnityToKernel χ s h) :=
  (rfl)

/-- **The antidiagonal embedding on points** is `ζ ↦ (ζ⁻¹, s(ζ))`. -/
@[simp↓] -- Apply before `BialgHom.mapDomain_apply` unfolds the left side.
theorem pointsMulEquiv_mapDomain_kernelAntidiagonal {A : Type w} [CommRing A] [Algebra R A]
    (ζ : rootsOfUnity n A) :
    AffineGroup.Product.pointsMulEquiv (BialgHom.mapDomain (kernelAntidiagonal χ s h).hom
        ((RootsOfUnityGroup.pointsMulEquiv n).symm ζ)) =
      ((pointsMulEquiv (R := R)).symm (ζ : Aˣ)⁻¹,
        BialgHom.mapDomain (rootsOfUnityToKernel χ s h).hom
          ((RootsOfUnityGroup.pointsMulEquiv n).symm ζ)) := by
  rw [kernelAntidiagonal_def, _root_.CommHopfAlgCat.tensorProductDesc_hom,
    AffineGroup.Product.pointsMulEquiv_mapDomain_mulBialgHom_comp_map, MonoidHom.prod_apply,
    _root_.CommHopfAlgCat.hom_ofHom, BialgHom.mapDomain_restrictToRootsOfUnityGroup,
    Cocharacter.pointsHom_oppositeCocharacter, Cocharacter.pointsHom_apply, BialgHom.mapDomain_id,
    MonoidHom.id_apply, pointsMulEquiv_symm_apply]

/-- The antidiagonal embedding is injective on points. -/
theorem mapDomain_kernelAntidiagonal_injective (A : Type w) [CommRing A] [Algebra R A] :
    Function.Injective (BialgHom.mapDomain (A := A) (kernelAntidiagonal χ s h).hom) := by
  refine (EquivLike.injective_comp (RootsOfUnityGroup.pointsMulEquiv (R := R) (A := A) n).symm
    _).mp fun ζ ζ' hζ ↦ ?_
  have key (ζ : rootsOfUnity n A) :=
    congrArg Prod.fst (pointsMulEquiv_mapDomain_kernelAntidiagonal χ s h ζ)
  exact Subtype.ext <| inv_injective <| (pointsMulEquiv (R := R)).symm.injective <|
    (key ζ).symm.trans <| (congrArg (fun x ↦ (AffineGroup.Product.pointsMulEquiv x).1) hζ).trans
      (key ζ')

/-- **The kernel of `𝔾_m × ker χ → G` on points is the antidiagonal `μ_n`.** -/
theorem mapDomain_kernelCover_eq_one_iff (A : Type w) [CommRing A] [Algebra R A]
    (x : WithConv (R[T;T⁻¹] ⊗[R] _root_.CommHopfAlgCat.quotient H (kernelHopfIdeal χ) →ₐ[R] A)) :
    BialgHom.mapDomain (kernelCover χ s hc).hom x = 1 ↔
      x ∈ Set.range (BialgHom.mapDomain (A := A) (kernelAntidiagonal χ s h).hom) := by
  have key (ζ : rootsOfUnity n A) : BialgHom.mapDomain (kernelCover χ s hc).hom
      (BialgHom.mapDomain (kernelAntidiagonal χ s h).hom
        ((RootsOfUnityGroup.pointsMulEquiv n).symm ζ)) = 1 := by
    rw [mapDomain_kernelCover, pointsMulEquiv_mapDomain_kernelAntidiagonal,
      MulEquiv.apply_symm_apply, mapDomain_mkQuotient_mapDomain_rootsOfUnityToKernel, map_inv,
      inv_mul_cancel]
  constructor
  · intro hx
    set c := pointsMulEquiv (AffineGroup.Product.pointsMulEquiv x).1
    have hcn : c⁻¹ ∈ rootsOfUnity n A := by
      have := mapDomain_mapDomain_kernelCover χ s h hc x
      rw [hx, map_one] at this
      rw [inv_mem_iff, mem_rootsOfUnity, ← map_pow, ← this, map_one]
    refine ⟨(RootsOfUnityGroup.pointsMulEquiv n).symm ⟨c⁻¹, hcn⟩,
      eq_of_mapDomain_kernelCover_eq χ s hc ?_ ((key _).trans hx.symm)⟩
    rw [pointsMulEquiv_mapDomain_kernelAntidiagonal, inv_inv, MulEquiv.symm_apply_apply]
  · rintro ⟨z, rfl⟩
    obtain ⟨ζ, rfl⟩ := (RootsOfUnityGroup.pointsMulEquiv n).symm.surjective z
    exact key ζ

include hn in
/-- **The short exact sequence `1 → μ_n → 𝔾_m × ker χ → G → 1`**, for a character `χ` of `G` and a
central cocharacter `s` with `χ(s(c)) = cⁿ`, `n ≠ 0`. The first map is `ζ ↦ (ζ⁻¹, s(ζ))` and the
second is `(c, k) ↦ s(c) k`. -/
theorem isShortExact_kernelCover :
    IsShortExact (kernelCover χ s hc) (kernelAntidiagonal χ s h) :=
  isShortExact_of_points _ _ (fun A _ _ ↦ mapDomain_kernelCover_eq_one_iff χ s h hc A)
    (fun A _ _ ↦ mapDomain_kernelAntidiagonal_injective χ s h A)
    (faithfullyFlat_kernelCover χ s h hc hn)

end Cover

end TauCeti.MultiplicativeGroup
