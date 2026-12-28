/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.Algebra.Module.PseudoCoherent.FiniteProjectiveDimension

/-!
# Finite projective lattices inside a given one

Let `K` be the localization of a commutative ring `B` at a multiplicative set `S`, and let
`f : M → V` be an injective localization map at `S` from a finitely generated projective `B`-module
to a `K`-module, for instance `Bⁿ → Kⁿ`. The finite projective lattices `Λ ⊆ V`
(`TauCeti.ProjectiveLattice`) contained in the image of `M` are the same as the submodules
`N ⊆ M` whose quotient `M ⧸ N` is `S`-torsion and `1`-fpd, that is, has a resolution by finitely
generated projective `B`-modules of length at most one (`TauCeti.Module.IsFPD`).

Suppose that `S` consists of nonzerodivisors and that `B` is small for the universe of `M`. Then, by
`TauCeti.Module.isFPD_one_iff_finite_and_hasProjectiveDimensionLE`, an `S`-torsion quotient `M ⧸ N`
is `1`-fpd exactly when its projective dimension is at most one.

## Main definitions

* `TauCeti.ProjectiveLattice.orderIsoSubmodule`: the lattices contained in the image of `M`, as
  submodules of `M` with `S`-torsion `1`-fpd quotient.
* `TauCeti.ProjectiveLattice.standardOrderIsoSubmodule`: the case of the standard lattice, giving
  the lattices in `K^ι` contained in `B^ι` as submodules of `B^ι`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
-/

public section

namespace TauCeti.ProjectiveLattice

open Function LinearMap

variable {B K V M : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
variable [AddCommGroup M] [Module B M] [Module.Finite B M] [Module.Projective B M]
variable (S : Submonoid B) [IsLocalization S K]

include S in
/-- Let `f : M → V` be an injective localization map at `S` from a finitely generated projective
`B`-module to a `K`-module. The image of a submodule `N` of `M` is a finite projective lattice in
`V` exactly when `M ⧸ N` is `1`-fpd and `S`-torsion. -/
theorem isFPD_one_and_isTorsion'_quotient_iff (f : M →ₗ[B] V) [IsLocalizedModule S f]
    (hf : Injective f) (N : Submodule B M) :
    Module.IsFPD B (M ⧸ N) 1 ∧ Module.IsTorsion' (M ⧸ N) S ↔
      ((N.map f).FG ∧ Module.Projective B (N.map f)) ∧
        Submodule.span K (N.map f : Set V) = ⊤ := by
  let e : ker N.mkQ ≃ₗ[B] N.map f :=
    (LinearEquiv.ofEq _ _ N.ker_mkQ).trans (N.equivMapOfInjective f hf)
  rw [Submodule.isTorsion'_quotient_iff_localized'_eq_top (A := K) N S f,
    Submodule.localized'_eq_span, Submodule.map_coe,
    Module.IsFPD.succ_iff_ker (m := 0) N.mkQ_surjective, Module.IsFPD.zero_iff,
    ← Module.Finite.iff_fg, Module.Finite.equiv_iff e]
  exact and_congr_left' (and_congr_right' ⟨fun _ ↦ .of_equiv e, fun _ ↦ .of_equiv e.symm⟩)

/-- **Lattices as submodules with isogeny cokernel quotient.** Let `f : M → V` be an injective
localization map at `S` from a finitely generated projective `B`-module to a `K`-module. Taking
preimages under `f` identifies the finite projective lattices of `V` contained in the range of `f`
with the submodules `N` of `M` for which `M ⧸ N` is `1`-fpd and `S`-torsion. -/
noncomputable def orderIsoSubmodule (f : M →ₗ[B] V) [IsLocalizedModule S f] (hf : Injective f) :
    {Λ : ProjectiveLattice B K V // Λ.toSubmodule ≤ range f} ≃o
      {N : Submodule B M // Module.IsFPD B (M ⧸ N) 1 ∧ Module.IsTorsion' (M ⧸ N) S} where
  toFun Λ := ⟨Λ.val.toSubmodule.comap f, by
    rw [isFPD_one_and_isTorsion'_quotient_iff (K := K) S f hf,
      Submodule.map_comap_eq_of_le Λ.property]
    exact ⟨⟨Λ.val.fg, Λ.val.projective⟩, Λ.val.span_eq_top⟩⟩
  invFun N :=
    have h := (isFPD_one_and_isTorsion'_quotient_iff (K := K) S f hf N.val).mp N.property
    ⟨⟨N.val.map f, h.1.1, h.1.2, h.2⟩, map_le_range⟩
  left_inv Λ := Subtype.ext <| toSubmodule_injective <| Submodule.map_comap_eq_of_le Λ.property
  right_inv N := Subtype.ext <| Submodule.comap_map_eq_of_injective hf _
  map_rel_iff' {Λ Λ'} := by
    rw [Equiv.coe_fn_mk, Subtype.mk_le_mk, ← Submodule.map_le_iff_le_comap,
      Submodule.map_comap_eq_of_le Λ.property, toSubmodule_le_toSubmodule, Subtype.coe_le_coe]

@[simp]
theorem coe_orderIsoSubmodule_apply (f : M →ₗ[B] V) [IsLocalizedModule S f] (hf : Injective f)
    (Λ : {Λ : ProjectiveLattice B K V // Λ.toSubmodule ≤ range f}) :
    (orderIsoSubmodule S f hf Λ : Submodule B M) = Λ.val.toSubmodule.comap f :=
  (rfl)

@[simp]
theorem toSubmodule_orderIsoSubmodule_symm_apply (f : M →ₗ[B] V) [IsLocalizedModule S f]
    (hf : Injective f)
    (N : {N : Submodule B M // Module.IsFPD B (M ⧸ N) 1 ∧ Module.IsTorsion' (M ⧸ N) S}) :
    ((orderIsoSubmodule (K := K) S f hf).symm N).val.toSubmodule = N.val.map f :=
  (rfl)

/-- The lattice of a submodule `N` of `M` consists of the images under `f` of the vectors of `N`. -/
@[simp]
theorem mem_orderIsoSubmodule_symm_apply {f : M →ₗ[B] V} [IsLocalizedModule S f] {hf : Injective f}
    {N : {N : Submodule B M // Module.IsFPD B (M ⧸ N) 1 ∧ Module.IsTorsion' (M ⧸ N) S}} {y : V} :
    y ∈ ((orderIsoSubmodule (K := K) S f hf).symm N).val ↔ ∃ x ∈ N.val, f x = y := by
  rw [← mem_toSubmodule, toSubmodule_orderIsoSubmodule_symm_apply, Submodule.mem_map]

section Standard

variable (K) (ι : Type*) [Finite ι] [FaithfulSMul B K]

/-- **Lattices in the standard lattice.** The finite projective lattices `Λ ⊆ K^ι` contained in
`B^ι` are the submodules `N` of `B^ι` for which `B^ι ⧸ N` is `1`-fpd and `S`-torsion. The lattice
`Λ` corresponds to the vectors of `B^ι` whose image in `K^ι` lies in `Λ`. -/
noncomputable def standardOrderIsoSubmodule :
    {Λ : ProjectiveLattice B K (ι → K) // Λ ≤ standard B K ι} ≃o
      {N : Submodule B (ι → B) //
        Module.IsFPD B ((ι → B) ⧸ N) 1 ∧ Module.IsTorsion' ((ι → B) ⧸ N) S} :=
  -- `IsLocalizedModule.pi` is about `LinearMap.pi`, which is `compLeft` only after unfolding.
  haveI : IsLocalizedModule S ((Algebra.linearMap B K).compLeft ι) := by
    convert IsLocalizedModule.pi S fun _ : ι ↦ Algebra.linearMap B K
    ext
    simp
  have hker : ker ((Algebra.linearMap B K).compLeft ι) = ⊥ := by
    rw [ker_compLeft, ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective B K), Submodule.pi_univ_bot]
  (Subtype.orderIso fun Λ ↦ by
    rw [← toSubmodule_le_toSubmodule, toSubmodule_standard]).trans
    (orderIsoSubmodule S ((Algebra.linearMap B K).compLeft ι) (ker_eq_bot.mp hker))

variable {K ι}

@[simp]
theorem mem_standardOrderIsoSubmodule_apply
    {Λ : {Λ : ProjectiveLattice B K (ι → K) // Λ ≤ standard B K ι}} {x : ι → B} :
    x ∈ (standardOrderIsoSubmodule K S ι Λ : Submodule B (ι → B)) ↔
      (fun i ↦ algebraMap B K (x i)) ∈ Λ.val := by
  have hx : (Algebra.linearMap B K).compLeft ι x = fun i ↦ algebraMap B K (x i) := by ext; simp
  rw [standardOrderIsoSubmodule, OrderIso.trans_apply, coe_orderIsoSubmodule_apply,
    Submodule.mem_comap, Subtype.orderIso_apply_coe, mem_toSubmodule, hx]

/-- The lattice of a submodule `N` of `B^ι` consists of the images in `K^ι` of the vectors of
`N`. -/
@[simp]
theorem mem_standardOrderIsoSubmodule_symm_apply
    {N : {N : Submodule B (ι → B) //
      Module.IsFPD B ((ι → B) ⧸ N) 1 ∧ Module.IsTorsion' ((ι → B) ⧸ N) S}} {y : ι → K} :
    y ∈ ((standardOrderIsoSubmodule K S ι).symm N).val ↔
      ∃ x ∈ N.val, (fun i ↦ algebraMap B K (x i)) = y := by
  rw [standardOrderIsoSubmodule, OrderIso.symm_trans_apply, ← OrderIso.coe_symm_toEquiv,
    Subtype.orderIso_toEquiv, Equiv.subtypeEquivRight_symm_apply_coe,
    mem_orderIsoSubmodule_symm_apply]
  simp [funext_iff]

end Standard

end TauCeti.ProjectiveLattice
