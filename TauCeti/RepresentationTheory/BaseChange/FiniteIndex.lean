/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.BaseChange.DefinedOver
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Spectrum
import TauCeti.RepresentationTheory.BaseChange.Endomorphism
import TauCeti.RepresentationTheory.BaseChange.OfGL
import TauCeti.RepresentationTheory.Induction.Basic
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.RepresentationTheory.Induction.Imprimitivity
import TauCeti.RepresentationTheory.Subrepresentation.RelativeMaschke
import TauCeti.RingTheory.Finiteness.Descent
import TauCeti.RingTheory.Idempotents.Corner.BaseChange

/-!
# Fields of definition and subgroups of finite index

Let `k` be an algebraically closed field and `L` a commutative local `k`-algebra, for instance a
field extension of `k`. A representation `ρ` of a group `G` on a finitely generated `L`-module is
defined over `k` if its restriction to a subgroup `H` of finite index is, provided that the index is
invertible in `k` (`Representation.isDefinedOver_of_comp_subtype`). The group `G` can be infinite,
and `ρ` need not be semisimple.

The proof has two steps.

* A direct summand of a finitely generated representation defined over `k` is defined over `k`
  (`Representation.IsDefinedOver.of_comp_eq_id`). A direct summand of `L ⊗ W₀` is the image of an
  idempotent of `L ⊗ End_G(W₀)`, and each idempotent of this algebra is conjugate to an idempotent
  of `End_G(W₀)` (`IsIdempotentElem.exists_units_mul_one_tmul_mul_eq`).
* If the index of `H` is invertible, then `ρ` is a direct summand of the representation induced from
  its restriction to `H`. The induced representation is defined over `k` if the restriction is.

If `L` is a field, this applies to a group with an element `τ` that generates a subgroup of finite
index invertible in `k`. By the Jordan form, the restriction to this subgroup is defined over `k` if
the eigenvalues of `ρ τ` are in `k`. This is the case if a positive power `ρ τ ^ m` is conjugate to
its own `q`-th power for some `q ≠ 1`
(`Matrix.GeneralLinearGroup.exists_monoidHom_conj_map_of_mul_mul_inv_eq_pow`).

## Main results

* `Representation.IsDefinedOver.of_comp_eq_id`: direct summands of representations defined over `k`.
* `Representation.isDefinedOver_of_comp_subtype`: descent from a subgroup of finite index.
* `Matrix.GeneralLinearGroup.exists_monoidHom_conj_map_of_mul_mul_inv_eq_pow`: homomorphisms to
  `GL_n(L)` that are conjugate to homomorphisms to `GL_n(k)`.

## References

* D. G. Higman, *Modules with a group of operators*, Duke Math. J. **21** (1954), 369–376, for
  the summand of an induced representation.
* C. W. Curtis and I. Reiner, *Representation theory of finite groups and associative algebras*,
  §29 and §63.
-/

public section

open TensorProduct
open scoped MonoidAlgebra

namespace Representation

variable {k L G V W : Type*} [Field k] [IsAlgClosed k] [CommRing L] [IsLocalRing L]
  [Algebra k L] [AddCommGroup V] [Module L V] [Module k V] [IsScalarTower k L V]
  [AddCommGroup W] [Module L W] [Module k W] [IsScalarTower k L W]

/-- A direct summand of the extension of scalars of a finite-dimensional representation `τ` over an
algebraically closed field `k` is defined over `k`. -/
private theorem isDefinedOver_of_comp_eq_id_baseChange {W₀ : Type*} [Monoid G] [AddCommGroup W₀]
    [Module k W₀] [FiniteDimensional k W₀] {ρ : Representation L G V} {τ : Representation k G W₀}
    (i : IntertwiningMap ρ (τ.baseChange L)) (p : IntertwiningMap (τ.baseChange L) ρ)
    (h : ∀ x, p (i x) = x) : ρ.IsDefinedOver k := by
  have : Module.Finite k[G] τ.asModule := .of_restrictScalars_finite k _ _
  have hip : IsIdempotentElem (i.comp p) := IntertwiningMap.ext <| LinearMap.ext fun x ↦ by simp [h]
  let : Ring (IntertwiningMap τ τ) := Algebra.semiringToRing k
  let Φ := intertwiningMapBaseChangeAlgEquivOfFree (L := L) τ
  obtain ⟨e, v, he, hv⟩ := (hip.map Φ.symm).exists_units_mul_one_tmul_mul_eq
  -- The idempotent `i ∘ p` is `u' ∘ (L ⊗ e) ∘ u` for an automorphism `u` with inverse `u'`.
  let u : IntertwiningMap (τ.baseChange L) (τ.baseChange L) := Φ v
  let u' : IntertwiningMap (τ.baseChange L) (τ.baseChange L) := Φ ↑v⁻¹
  have hu (y) : u' (e.baseChange L (u y)) = i (p y) := by
    have := congrArg Φ hv
    rw [map_mul, map_mul, Φ.apply_symm_apply] at this
    simpa [Φ] using congr($this y)
  have huu' (y) : u (u' y) = y := by
    rw [← IntertwiningMap.mul_apply, ← map_mul, v.mul_inv, map_one, IntertwiningMap.coe_one, id_eq]
  -- Split `e` as an inclusion after a retraction onto its range, and extend scalars.
  let r := e.codRestrict e.range fun w ↦ ⟨w, rfl⟩
  have hr (w) : (r w : W₀) = e w := e.codRestrict_apply_coe e.range _ w
  have hrL (y) : e.range.subtype.baseChange L (r.baseChange L y) = e.baseChange L y := by
    rw [← IntertwiningMap.comp_apply, ← IntertwiningMap.baseChange_comp]
    congr 2
    exact IntertwiningMap.ext (LinearMap.ext fun w ↦ by simpa using hr w)
  have hrL' (y) : r.baseChange L (e.range.subtype.baseChange L y) = y := by
    have hr' : r.comp e.range.subtype = .id _ :=
      IntertwiningMap.ext <| LinearMap.ext fun ⟨_, w, hw⟩ ↦ Subtype.ext <| by
        subst hw
        simpa [hr] using congr($he w)
    rw [← IntertwiningMap.comp_apply, ← IntertwiningMap.baseChange_comp, hr']
    simp [IntertwiningMap.coe_baseChange]
  let F := (p.comp u').comp (e.range.subtype.baseChange L)
  refine isDefinedOver_of_equiv _ (F.ofBijective (Function.bijective_iff_has_inverse.2
    ⟨(r.baseChange L).comp (u.comp i), fun y ↦ ?_, fun x ↦ ?_⟩))
  · simp [F, ← hu, huu', ← hrL, hrL']
  · simp [F, hrL, hu, h]

/-- **Direct summands of representations defined over an algebraically closed field.** Let `σ` be a
representation on a finitely generated module over a commutative local algebra `L` over the
algebraically closed field `k`, for instance a field extension of `k`. If `σ` is defined over `k`,
then so is each direct summand of `σ`. -/
theorem IsDefinedOver.of_comp_eq_id [Monoid G] {ρ : Representation L G V}
    {σ : Representation L G W} [Module.Finite L W] (hσ : σ.IsDefinedOver k)
    (i : IntertwiningMap ρ σ) (p : IntertwiningMap σ ρ) (h : p.comp i = .id ρ) :
    ρ.IsDefinedOver k := by
  obtain ⟨W₀, hW₀⟩ := isDefinedOver_iff.1 hσ
  let ε := W₀.baseChangeEquivOfIsBaseChange hW₀
  have : Module.Finite k W₀.toSubmodule := .of_isBaseChange_of_faithfullyFlat hW₀
  exact isDefinedOver_of_comp_eq_id_baseChange (ε.symm.toIntertwiningMap.comp i)
    (p.comp ε.toIntertwiningMap) fun x ↦ by simpa using congr($h x)

/-- **Descent of the field of definition from a subgroup of finite index.** Let `ρ` be a
representation of `G` on a finitely generated module over a commutative local algebra `L` over the
algebraically closed field `k`, for instance a field extension of `k`. Let `H` be a subgroup of
finite index invertible in `k`. If the restriction of `ρ` to `H` is defined over `k`, then so is
`ρ`. -/
theorem isDefinedOver_of_comp_subtype [Group G] {ρ : Representation L G V} [Module.Finite L V]
    (H : Subgroup G) [NeZero (H.index : k)] (h : IsDefinedOver k (ρ.comp H.subtype)) :
    ρ.IsDefinedOver k := by
  have : H.FiniteIndex := ⟨fun h ↦ NeZero.ne (H.index : k) (by simp [h])⟩
  have hH : IsUnit (H.index : L) := by
    simpa using (NeZero.ne (H.index : k)).isUnit.map (algebraMap k L)
  -- A `k`-form `V₀` of the restriction, as an `H`-stable submodule of `ρ.restrictScalars k`.
  obtain ⟨V₀, ε, hε, _⟩ : ∃ (V₀ : Subrepresentation ((ρ.restrictScalars k).comp H.subtype))
      (ε : (V₀.toRepresentation.baseChange L).Equiv (ρ.comp H.subtype)),
      (∀ c v, ε (c ⊗ₜ v) = c • (v : V)) ∧ Module.Finite k V₀.toSubmodule := by
    have hρ : (ρ.restrictScalars k).comp H.subtype = restrictScalars k (ρ.comp H.subtype) := by
      ext; simp
    obtain ⟨V₀, hV₀⟩ := isDefinedOver_iff.1 h
    rw [hρ]
    exact ⟨V₀, V₀.baseChangeEquivOfIsBaseChange hV₀, V₀.baseChangeEquivOfIsBaseChange_tmul hV₀,
      .of_isBaseChange_of_faithfullyFlat hV₀⟩
  let σ := V₀.toRepresentation
  -- The extension to `L` of the map `Ind V₀ → V`, `⟦g ⊗ v⟧ ↦ ρ g⁻¹ v`.
  let p₀ := V₀.indLift
  let p : IntertwiningMap ((ind H.subtype σ).baseChange L) ρ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (p₀.toLinearMap.liftBaseChange L)
      ((LinearMap.isIntertwiningMap_liftBaseChange_iff _ ρ _).2 fun g x ↦ by
        simpa using p₀.isIntertwining _ _ g x).isIntertwining
  -- The generators `⟦1 ⊗ v⟧` give an `H`-equivariant section of `p`.
  let j := (IndV.mk H.subtype σ 1).baseChange L
  have hj (h : H) : j ∘ₗ σ.baseChange L h = (ind H.subtype σ).baseChange L h ∘ₗ j := by
    rw [baseChange_apply, baseChange_apply, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp]
    exact congrArg _ <| LinearMap.ext fun v ↦ by
      simpa only [LinearMap.coe_comp, Function.comp_apply, Subgroup.subtype_apply] using
        (ind_apply_map_mk_one H.subtype σ h v).symm
  have hpj : p.toLinearMap ∘ₗ j = ε.toLinearEquiv.toLinearMap :=
    TensorProduct.AlgebraTensorModule.ext fun c v ↦ by
      simpa [p, p₀, j, hε] using congrArg (c • ·) (V₀.indLift_mk 1 v)
  obtain ⟨i, hi⟩ := p.exists_comp_eq_id_of_isUnit_index H hH
    (j ∘ₗ ε.symm.toLinearEquiv.toLinearMap)
    (fun h hh x ↦ by
      have h₁ := ε.symm.toIntertwiningMap.isIntertwining _ _ ⟨h, hh⟩ x
      have h₂ := congr($(hj ⟨h, hh⟩) (ε.symm x))
      simp only [LinearMap.coe_comp, Function.comp_apply, IntertwiningMap.coe_toLinearMap,
        Equiv.coe_toIntertwiningMap, MonoidHom.comp_apply, Subgroup.subtype_apply] at h₁ h₂ ⊢
      rw [h₁, h₂])
    (fun x ↦ by simpa using congr($hpj (ε.symm x)))
  have := finite_indV σ
  exact (isDefinedOver_baseChange (K := L) (ind H.subtype σ)).of_comp_eq_id i p hi

end Representation

namespace Matrix.GeneralLinearGroup

open Representation

/-- **Homomorphisms to `GL_n` that are defined over an algebraically closed subfield.** Let `L` be
an extension of the algebraically closed field `k`, and `ρ : G →* GL_n(L)`. Suppose that `τ` in `G`
generates a subgroup of finite index invertible in `k`, and that a power `ρ τ ^ m`, for `m ≠ 0`, is
conjugate to its own `q`-th power, for `q ≠ 1`. Then `ρ` is conjugate to a homomorphism with values
in `GL_n(k)`. -/
theorem exists_monoidHom_conj_map_of_mul_mul_inv_eq_pow {k L G ι : Type*} [Field k] [IsAlgClosed k]
    [Field L] [Algebra k L] [Group G] [Fintype ι] [DecidableEq ι] (ρ : G →* GL ι L) {τ : G}
    [NeZero ((Subgroup.zpowers τ).index : k)] {m q : ℕ} (hm : m ≠ 0) (hq : q ≠ 1) {g : GL ι L}
    (h : g * ρ τ ^ m * g⁻¹ = (ρ τ ^ m) ^ q) :
    ∃ (ρ₀ : G →* GL ι k) (P : GL ι L), ∀ x, P * (ρ₀ x).map (algebraMap k L) * P⁻¹ = ρ x := by
  refine isDefinedOver_ofGL_iff.1 (isDefinedOver_of_comp_subtype (Subgroup.zpowers τ) ?_)
  obtain ⟨v, hv⟩ := exists_isConj_map_of_mul_mul_inv_eq_pow (k := k) hm hq h
  obtain ⟨P, hP⟩ := isConj_iff.1 hv
  -- Inflate to the infinite cyclic group, where the matrix `v` gives a homomorphism.
  rw [← Subgroup.range_zpowersHom,
    ← isDefinedOver_comp_iff_of_surjective (zpowersHom G τ).rangeRestrict_surjective,
    MonoidHom.comp_assoc, MonoidHom.subtype_comp_rangeRestrict, ← ofGL_comp]
  refine isDefinedOver_ofGL_iff.2 ⟨zpowersHom _ v, P, fun x ↦ ?_⟩
  simp [map_zpow, ← hP, conj_zpow]

end Matrix.GeneralLinearGroup
