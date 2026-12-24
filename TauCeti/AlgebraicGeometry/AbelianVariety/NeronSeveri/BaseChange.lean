/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri.Tensor
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.FieldExtension
import Mathlib.RingTheory.Flat.Localization

/-!
# The Néron–Severi group under extension of the base field

Let `A` be an abelian variety over a field `K` and `L / K` a field extension, with base change
`A_L` and projection `π : A_L ⟶ A` (`TauCeti.AlgebraicGeometry.AbelianVariety.baseChangeπ`).

* `Pic⁰` descends: a class `c` on `A` lies in `Pic⁰(A)` exactly when `π^*c` lies in `Pic⁰(A_L)`
  (`AbelianVariety.pullback_baseChangeπ_mem_picZero_iff`). This is the field case of
  `TauCeti.GroupScheme.mumfordClass_pullback_fst_eq_one_iff`: a line bundle on the proper
  integral scheme `A ×_K A` that becomes trivial over `L` is trivial.
* Hence pullback along `π` induces an injective homomorphism
  `NS(A) → NS(A_L)` (`AbelianVariety.NeronSeveri.baseChange`,
  `AbelianVariety.NeronSeveri.baseChange_injective`), compatible with pullback along
  homomorphisms of abelian varieties (`AbelianVariety.NeronSeveri.baseChange_pullback`), and,
  since `ℚ` is flat over `ℤ`, an injective `ℚ`-linear map `NS(A)_ℚ → NS(A_L)_ℚ`
  (`AbelianVariety.NeronSeveri.rationalBaseChange_injective`).
* In particular the rank of `NS(A)` is at most the geometric Picard number
  `ρ(A) = dim_ℚ NS(A_{K^alg})_ℚ` whenever the latter space is finite-dimensional
  (`AbelianVariety.finrank_rationalNeronSeveri_le_picardNumber`). Finite generation of the
  geometric Néron–Severi group, which removes this hypothesis, is a separate theorem.

The map `NS(A) → NS(A_L)` is not surjective in general, and its image need not be the subgroup of
classes fixed by `Aut(L / K)`: a Galois-invariant class over `K^sep` need not come from a line
bundle over `K`. Surjectivity for an extension of algebraically closed fields, which makes the
Picard number independent of the algebraically closed field, needs the theorem of the cube and is
not proved here.

## References

* D. Mumford, *Abelian Varieties*, §8, the definition of `Pic⁰`, and §13.
* J. S. Milne, *Abelian Varieties* (2022 revision), Corollary 12.8.
* B. Conrad, *Polarizations*, the discussion of the `Pic⁰` kernel and of the descent obstruction,
  p. 8.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped CategoryTheory.Obj

variable {K : Type u} [Field K] (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]

/-- Descent of `Pic⁰` for an object of `CommGrp` equal to the base change of `A`, stated for an
arbitrary such object so that the equation can be eliminated. -/
private theorem mumfordClass_pullback_eqToHom_fst_eq_one_iff {F : Type u} [Field F]
    (g : Spec (.of F) ⟶ Spec (.of K)) (Q : CommGrp (Over (Spec (.of F))))
    (h : Q = (Over.pullback g).mapCommGrp.obj (CommGrp.mk A.toOver))
    (c : LineBundleClass A.toScheme) :
    GroupScheme.mumfordClass Q.X (LineBundleClass.pullback
      (eqToHom (congrArg (fun Q : CommGrp (Over (Spec (.of F))) ↦ Q.X.left) h) ≫
        Limits.pullback.fst A.toOver.hom g) c) = 1 ↔ GroupScheme.mumfordClass A.toOver c = 1 := by
  subst h
  simp only [eqToHom_refl]
  -- The object `((Over.pullback g).mapCommGrp.obj _).X` is `(Over.pullback g).obj A.toOver` by
  -- definition; state it in that form so that `Category.id_comp` applies.
  change GroupScheme.mumfordClass ((Over.pullback g).obj A.toOver)
    (LineBundleClass.pullback (𝟙 _ ≫ Limits.pullback.fst A.toOver.hom g) c) = 1 ↔ _
  rw [Category.id_comp]
  exact GroupScheme.mumfordClass_pullback_fst_eq_one_iff g

/-- **`Pic⁰` descends along a field extension.** A line-bundle class on an abelian variety `A`
over `K` is algebraically trivial exactly when its pullback to the base change `A_L` is. -/
theorem pullback_baseChangeπ_mem_picZero_iff {c : LineBundleClass A.toScheme} :
    LineBundleClass.pullback (A.baseChangeπ L) c ∈ (A.baseChange L).picZero ↔ c ∈ A.picZero := by
  rw [baseChangeπ_def, MonoidHom.mem_ker, MonoidHom.mem_ker]
  exact mumfordClass_pullback_eqToHom_fst_eq_one_iff A _ (CommGrp.mk (A.baseChange L).toOver)
    (commGrpMk_baseChange_toOver A L) c

namespace NeronSeveri

open GroupScheme

/-- The base change `NS(A) → NS(A_L)` along a field extension `L / K`, induced by pullback of
line-bundle classes along the projection `A_L ⟶ A`. -/
noncomputable def baseChange : NeronSeveri A →* NeronSeveri (A.baseChange L) :=
  MumfordQuotient.lift (MumfordQuotient.mk.comp (LineBundleClass.pullbackHom (A.baseChangeπ L)))
    fun _ hc ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, LineBundleClass.pullbackHom_apply,
        MumfordQuotient.mk_eq_one_iff]
      exact (pullback_baseChangeπ_mem_picZero_iff A L).mpr hc

/-- The base change of Néron–Severi groups is induced by pullback of line-bundle classes. -/
@[simp]
theorem baseChange_mk (c : LineBundleClass A.toScheme) :
    baseChange A L (MumfordQuotient.mk c) =
      MumfordQuotient.mk (LineBundleClass.pullback (A.baseChangeπ L) c) := by
  simp [baseChange, LineBundleClass.pullbackHom_apply]

/-- The base change of Néron–Severi groups commutes with pullback along a homomorphism of abelian
varieties and along its base change. -/
theorem baseChange_pullback {B : AbelianVariety K} (f : A ⟶ B) (x : NeronSeveri B) :
    baseChange A L (MumfordQuotient.pullback (Hom.toOverHom f) x) =
      MumfordQuotient.pullback (Hom.toOverHom (Hom.baseChange f L)) (baseChange B L x) := by
  obtain ⟨c, rfl⟩ := MumfordQuotient.mk_surjective x
  simp only [MumfordQuotient.pullback_mk, baseChange_mk, LineBundleClass.pullback_comp]
  exact congrArg (LineBundleClass.pullback · c |> MumfordQuotient.mk)
    (isPullback_toSchemeHom_baseChange f L).w.symm

/-- **The Néron–Severi group injects under field extension.** Two line-bundle classes on `A` with
the same Néron–Severi class after extending the base field already have the same Néron–Severi
class over `K`. -/
theorem baseChange_injective : Function.Injective (baseChange A L) :=
  (MumfordQuotient.injective_iff_map_mk_eq_one _).mpr fun c hc ↦ by
    rw [baseChange_mk, MumfordQuotient.mk_eq_one_iff,
      pullback_baseChangeπ_mem_picZero_iff] at hc
    exact MonoidHom.mem_ker.mp hc

/-- The base change `NS(A)_ℚ → NS(A_L)_ℚ` of rational Néron–Severi spaces along a field
extension `L / K`. -/
noncomputable def rationalBaseChange :
    RationalNeronSeveri A →ₗ[ℚ] RationalNeronSeveri (A.baseChange L) :=
  LinearMap.baseChange ℚ (baseChange A L).toAdditive.toIntLinearMap

/-- The rational base change is induced by the base change of Néron–Severi groups. -/
@[simp]
theorem rationalBaseChange_toRational (x : NeronSeveri A) :
    rationalBaseChange A L (toRational A (.ofMul x)) =
      toRational (A.baseChange L) (.ofMul (baseChange A L x)) := by
  simp [rationalBaseChange, toRational_apply]

/-- **The rational Néron–Severi space injects under field extension.** -/
theorem rationalBaseChange_injective : Function.Injective (rationalBaseChange A L) := by
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  rw [rationalBaseChange, LinearMap.baseChange_eq_lTensor]
  refine Module.Flat.lTensor_preserves_injective_linearMap _ ?_
  rw [AddMonoidHom.coe_toIntLinearMap, MonoidHom.coe_toAdditive]
  exact Additive.ofMul.injective.comp ((baseChange_injective A L).comp Additive.toMul.injective)

end NeronSeveri

/-- **The rank of `NS(A)` is at most the geometric Picard number.** If the rational Néron–Severi
space of `A_{K^alg}` is finite-dimensional, then `dim_ℚ NS(A)_ℚ ≤ ρ(A)`. -/
theorem finrank_rationalNeronSeveri_le_picardNumber
    [FiniteDimensional ℚ (RationalNeronSeveri (A.baseChange (AlgebraicClosure K)))] :
    Module.finrank ℚ (RationalNeronSeveri A) ≤ picardNumber A := by
  rw [picardNumber_def]
  exact LinearMap.finrank_le_finrank_of_injective
    (NeronSeveri.rationalBaseChange_injective A (AlgebraicClosure K))

end TauCeti.AlgebraicGeometry.AbelianVariety
