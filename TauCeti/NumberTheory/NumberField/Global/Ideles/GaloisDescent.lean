/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction

/-!
# Galois descent for ideles

For an extension of number fields `L/K`, the extension map of ideles `I_K → I_L` is injective
(`ideleExtension_injective`), and its image is fixed by every automorphism of `L/K`
(`smul_ideleExtension`). When `L/K` is Galois, its image is the set of ideles of `L` fixed by
`Gal(L/K)` (`mem_range_ideleExtension_iff`):

```text
I_K = (I_L)^{Gal(L/K)}.
```

Both are the corresponding statements for adeles (`adeleExtension_injective`,
`mem_range_adeleExtension_iff`), applied to an idele and to its inverse.

## Main results

* `TauCeti.GlobalNumberFields.ideleExtension_injective`: the extension map of ideles is
  injective.
* `TauCeti.GlobalNumberFields.smul_ideleExtension`: the ideles extended from `K` are fixed by
  every automorphism of `L/K`.
* `TauCeti.GlobalNumberFields.ideleClassEquiv_ideleClassExtension`: transport along
  compatible field isomorphisms commutes with extension of idele classes.
* `AlgEquiv.smul_ideleClassExtension`: extension of idele classes is Galois equivariant in a
  tower.
* `TauCeti.GlobalNumberFields.mem_range_ideleExtension_iff`: for `L/K` Galois, an idele of `L`
  is extended from `K` exactly when it is fixed by `Gal(L/K)`.
* `TauCeti.GlobalNumberFields.ideleClassExtension_bijective`: when `algebraMap K L` is
  surjective, extension of idele classes is bijective.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §2.
-/

public section

noncomputable section

open NumberField
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **The extension map of ideles is injective.** -/
theorem ideleExtension_injective : Function.Injective (ideleExtension K L) := fun a b h ↦
  Units.ext <| adeleExtension_injective K L <| by
    rw [← coe_ideleExtension, ← coe_ideleExtension, h]

variable {K L} in
/-- **Ideles extended from `K` are fixed by `Aut(L/K)`**: `σ • x = x` for an idele `x` of `K`,
extended to `L`, and an automorphism `σ` of `L/K`. -/
@[simp]
theorem smul_ideleExtension (σ : L ≃ₐ[K] L) (x : IdeleGroup (𝓞 K) K) :
    σ • ideleExtension K L x = ideleExtension K L x :=
  Units.ext <| by rw [coe_idele_smul, coe_ideleExtension, adeleGaloisAction_adeleExtension]

/-- **Transport commutes with extension of idele classes.** If ring isomorphisms `e : K ≃+* K'`
and `f : L ≃+* L'` of number fields are compatible with `K → L` and `K' → L'`, then transporting
the extension of an idele class `c` of `K` along `f` is extending the transport of `c` along `e`. -/
theorem ideleClassEquiv_ideleClassExtension {K' L' : Type*} [Field K'] [NumberField K'] [Field L']
    [NumberField L'] [Algebra K' L'] {e : K ≃+* K'} {f : L ≃+* L'}
    (c : IdeleClassGroup (𝓞 K) K) (hef : ∀ x, f (algebraMap K L x) = algebraMap K' L' (e x)) :
    ideleClassEquiv f (ideleClassExtension K L c) =
      ideleClassExtension K' L' (ideleClassEquiv e c) := by
  induction c using QuotientGroup.induction_on with
  | H a =>
    rw [ideleClassExtension_mk, ideleClassEquiv_mk, ideleClassEquiv_mk, ideleClassExtension_mk]
    refine congrArg _ (Units.ext ?_)
    simp only [Units.coe_map, coe_ideleExtension]
    exact adeleEquiv_adeleExtension K L hef a

/-- **Extension of idele classes is Galois equivariant**: for number fields `K ⊆ L` over a field
`F` with `K/F` normal, `σ ∈ Aut(L/F)` acts on the extension of an idele class `c` of `K` as the
extension of the action of the restriction of `σ` to `K` on `c`. -/
@[simp]
theorem _root_.AlgEquiv.smul_ideleClassExtension {F : Type*} [Field F] [Algebra F K] [Algebra F L]
    [IsScalarTower F K L] [Normal F K] (σ : L ≃ₐ[F] L) (c : IdeleClassGroup (𝓞 K) K) :
    σ • ideleClassExtension K L c =
      ideleClassExtension K L (AlgEquiv.restrictNormalHom K σ • c) := by
  rw [ideleClass_smul_eq_ideleClassEquiv σ,
    ideleClass_smul_eq_ideleClassEquiv (AlgEquiv.restrictNormalHom K σ)]
  exact ideleClassEquiv_ideleClassExtension K L c
    fun x ↦ (AlgEquiv.restrictNormal_commutes σ K x).symm

/-- **Galois descent for ideles**: for a Galois extension `L/K`, an idele of `L` is extended from
an idele of `K` exactly when it is fixed by every element of `Gal(L/K)`. -/
theorem mem_range_ideleExtension_iff [IsGalois K L] {a : IdeleGroup (𝓞 L) L} :
    a ∈ (ideleExtension K L).range ↔
      ∀ σ : L ≃ₐ[K] L, adeleGaloisAction K L σ a = a := by
  refine ⟨?_, fun ha ↦ ?_⟩
  · rintro ⟨b, rfl⟩ σ
    rw [coe_ideleExtension]
    exact adeleGaloisAction_adeleExtension K L σ b
  -- The inverse of a fixed idele is fixed, so both the idele and its inverse descend.
  have ha' (σ : L ≃ₐ[K] L) :
      adeleGaloisAction K L σ (a⁻¹ : IdeleGroup (𝓞 L) L) = (a⁻¹ : IdeleGroup (𝓞 L) L) :=
    Units.eq_inv_of_mul_eq_one_left (by rw [← ha σ, ← map_mul, Units.mul_inv, map_one])
  obtain ⟨b, hb⟩ := (mem_range_adeleExtension_iff K L).2 ha
  obtain ⟨c, hc⟩ := (mem_range_adeleExtension_iff K L).2 ha'
  have hbc : b * c = 1 :=
    adeleExtension_injective K L (by rw [map_mul, hb, hc, Units.mul_inv, map_one])
  refine ⟨⟨b, c, hbc, mul_comm c b ▸ hbc⟩, Units.ext ?_⟩
  rw [coe_ideleExtension]
  exact hb

/-- **Extension of idele classes along a surjective `algebraMap` is bijective**: when every
element of `L` comes from `K`, a principal idele of `L` extended from `K` is the extension of a
principal idele of `K`, and every idele of `L` is fixed by the trivial group `Gal(L/K)`, so it
descends to `K`. -/
theorem ideleClassExtension_bijective (h : Function.Surjective (algebraMap K L)) :
    Function.Bijective (ideleClassExtension K L) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx ↦ ?_, fun x ↦ ?_⟩
  · -- A principal idele of `L` extended from `K` is the extension of a principal idele of `K`.
    induction x using QuotientGroup.induction_on with | H a => ?_
    rw [ideleClassExtension_mk, QuotientGroup.eq_one_iff] at hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨c, hc⟩ := h y
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact y.ne_zero (by rw [← hc, map_zero])
    rw [QuotientGroup.eq_one_iff]
    refine ⟨Units.mk0 c hc0, ideleExtension_injective K L ?_⟩
    rw [ideleExtension_unitEmbedding, ← hy]
    exact congrArg _ (Units.ext hc)
  · -- Every idele of `L` is fixed by the trivial group `Gal(L/K)`, so it descends to `K`.
    induction x using QuotientGroup.induction_on with | H a => ?_
    have : IsGalois K L :=
      IsGalois.of_algEquiv (AlgEquiv.ofBijective (Algebra.ofId K L) ⟨(algebraMap K L).injective, h⟩)
    have hσ (σ : L ≃ₐ[K] L) : σ = 1 := AlgEquiv.ext fun x ↦ by
      obtain ⟨c, rfl⟩ := h x
      exact σ.commutes c
    obtain ⟨b, hb⟩ := (mem_range_ideleExtension_iff K L (a := a)).2 fun σ ↦ by
      rw [hσ σ, map_one, RingAut.one_apply]
    exact ⟨b, by rw [ideleClassExtension_mk, hb]⟩

end TauCeti.GlobalNumberFields
