/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.SecondFactor

/-!
# Bimodules homotopy equivalent to the identity act as the identity

The identity type `DA` bimodule `[I]` (`TauCeti.TypeDAStructure.identity`) is a unit for the box
tensor product: `M ⊠_I [I] ≃ M` for a strictly unital type `A` module `M`
(`TauCeti.TypeDAStructure.typeABoxTensorIdentityEquiv`). The bimodules met in practice, such as the
type `DA` bimodule of a mapping cylinder of the identity, are only homotopy equivalent to `[I]`.
This file shows that such a bimodule `P` still acts as the identity up to homotopy: homomorphisms
`f : P → [I]` and `g : [I] → P` induce morphisms of `A∞` modules

`M ⊠_I P → M ⊠_I [I] ≃ M` and `M ≃ M ⊠_I [I] → M ⊠_I P`

(`TauCeti.TypeDAHom.typeABoxTensorToSelf`, `TauCeti.TypeDAHom.typeABoxTensorOfSelf`), and homotopies
between `g ∘ f`, `f ∘ g` and the identities make them mutually inverse up to homotopy.

As `[I]` is left bounded (`TauCeti.TypeDAStructure.isLeftBounded_identity`), it is enough that `P`
is left bounded, and then `M` is arbitrary; otherwise the operations of `M` have to vanish from some
arity on. In particular the modules `M` with operations in every arity are allowed.

## Main definitions

* `TauCeti.TypeDAHom.typeABoxTensorToSelf`: the morphism `M ⊠_I P → M` of `f : P → [I]`.
* `TauCeti.TypeDAHom.typeABoxTensorOfSelf`: the morphism `M → M ⊠_I P` of `g : [I] → P`.

## Main results

* `TauCeti.TypeDAHom.nonempty_homotopy_typeABoxTensorOfSelf_comp_typeABoxTensorToSelf` and
  `TauCeti.TypeDAHom.nonempty_homotopy_typeABoxTensorToSelf_comp_typeABoxTensorOfSelf`: they are
  mutually inverse up to homotopy when `f` and `g` are.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2
  (the identity bimodule, box tensor products and their boundedness hypotheses).
-/

public section

namespace TauCeti

namespace TypeDAHom

open TypeDAStructure

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [CharP R 2] {d : A →ₗ[R] A}
  {S : Type*} [Fintype S] [DecidableEq S] {ι : S → A} {Y : Type*} [Fintype Y] [DecidableEq Y]
  {P : TypeDAStructure d d ι Y} {M : Type*} [AddCommGroup M] [Module R M]
  {Mm : UngradedAInfinityRightModule d M} (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
  (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) (hMu : Mm.IsStrictlyUnital ι)
  (hιo : ∀ s t, s ≠ t → ι s * ι t = 0) (hM1 : ∀ m, Mm.act 1 (fun _ => 1) m = m)
  (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)

/-- Strict morphisms along mutually inverse linear maps compose to the identity. -/
private theorem ofLinearMap_comp_ofLinearMap_eq_id {M' : Type*} [AddCommGroup M'] [Module R M']
    {Mm' : UngradedAInfinityRightModule d M'} {L : M →ₗ[R] M'} {L' : M' →ₗ[R] M}
    (hL : ∀ n a m, L (Mm.act n a m) = Mm'.act n a (L m))
    (hL' : ∀ n a m, L' (Mm'.act n a m) = Mm.act n a (L' m)) (h : ∀ m, L' (L m) = m) :
    (UngradedAInfinityRightModuleHom.ofLinearMap Mm' Mm L' hL').comp
        (UngradedAInfinityRightModuleHom.ofLinearMap Mm Mm' L hL) =
      UngradedAInfinityRightModuleHom.id Mm := by
  ext n a m
  cases n <;> simp [h]

/-- **The morphism `M ⊠_I P → M` induced by a homomorphism `f : P → [I]`** to the identity
bimodule: `M ⊠_I f` followed by the strict isomorphism `M ⊠_I [I] ≃ M`
(`TauCeti.TypeDAStructure.typeABoxTensorIdentityEquiv`). -/
noncomputable def typeABoxTensorToSelf (f : TypeDAHom P (identity ι hd hι hιι hsum)) :
    UngradedAInfinityRightModuleHom (P.typeABoxTensorModule hMu hι h) Mm :=
  (UngradedAInfinityRightModuleHom.ofLinearMap _ Mm
      (typeABoxTensorIdentityEquiv hd hι hιι hsum hMu hιo hM1).toLinearMap
      (typeABoxTensorIdentityEquiv_act hd hι hιι hsum hMu hιo hM1)).comp
    (f.typeABoxTensorHom hMu hι h (Or.inl (isLeftBounded_identity hd hι hιι hsum)))

/-- The components of `M ⊠_I P → M` sum those of `M ⊠ f` over the generators of `[I]`. -/
@[simp]
theorem typeABoxTensorToSelf_map_apply (f : TypeDAHom P (identity ι hd hι hιι hsum)) (n : ℕ)
    (a : Fin n → A) (ψ : P.typeABoxTensor Mm) :
    (f.typeABoxTensorToSelf hd hι hιι hsum hMu hιo hM1 h).map n a ψ =
      ∑ s, f.typeABoxMap Mm n a ψ s := by
  simp [typeABoxTensorToSelf]

/-- **The morphism `M → M ⊠_I P` induced by a homomorphism `g : [I] → P`** from the identity
bimodule: the strict isomorphism `M ≃ M ⊠_I [I]`
(`TauCeti.TypeDAStructure.typeABoxTensorIdentityEquiv`) followed by `M ⊠_I g`. -/
noncomputable def typeABoxTensorOfSelf (g : TypeDAHom (identity ι hd hι hιι hsum) P) :
    UngradedAInfinityRightModuleHom Mm (P.typeABoxTensorModule hMu hι h) :=
  (g.typeABoxTensorHom hMu hι (Or.inl (isLeftBounded_identity hd hι hιι hsum)) h).comp
    (UngradedAInfinityRightModuleHom.ofLinearMap Mm _
      (typeABoxTensorIdentityEquiv hd hι hιι hsum hMu hιo hM1).symm.toLinearMap
      (typeABoxTensorIdentityEquiv_symm_act hd hι hιι hsum hMu hιo hM1))

/-- The components of `M → M ⊠_I P` are those of `M ⊠ g` on the row vector `s ↦ m₂(m, ι s)`. -/
@[simp]
theorem coe_typeABoxTensorOfSelf_map_apply (g : TypeDAHom (identity ι hd hι hιι hsum) P) (n : ℕ)
    (a : Fin n → A) (m : M) :
    ((g.typeABoxTensorOfSelf hd hι hιι hsum hMu hιo hM1 h).map n a m : Y → M) =
      g.typeABoxMap Mm n a fun s => Mm.act 1 (fun _ => ι s) m := by
  rw [typeABoxTensorOfSelf, UngradedAInfinityRightModuleHom.comp_ofLinearMap_map_apply,
    coe_typeABoxTensorHom_map_apply]
  exact congrArg (g.typeABoxMap Mm n a) (funext fun s => by simp)

/-- **`M ⊠_I P → M → M ⊠_I P` is homotopic to the identity** when `g ∘ f` is homotopic to the
identity of `P`. -/
theorem nonempty_homotopy_typeABoxTensorOfSelf_comp_typeABoxTensorToSelf
    {f : TypeDAHom P (identity ι hd hι hιι hsum)} {g : TypeDAHom (identity ι hd hι hιι hsum) P}
    (H : (g.comp f hd).Homotopy (id P hιι hι)) :
    Nonempty (((g.typeABoxTensorOfSelf hd hι hιι hsum hMu hιo hM1 h).comp
        (f.typeABoxTensorToSelf hd hι hιι hsum hMu hιo hM1 h)).Homotopy
      (UngradedAInfinityRightModuleHom.id (P.typeABoxTensorModule hMu hι h))) := by
  -- The strict isomorphisms `M ⊠_I [I] ≃ M` cancel in the middle.
  have he : (g.typeABoxTensorOfSelf hd hι hιι hsum hMu hιo hM1 h).comp
      (f.typeABoxTensorToSelf hd hι hιι hsum hMu hιo hM1 h) =
      (g.typeABoxTensorHom hMu hι (Or.inl (isLeftBounded_identity hd hι hιι hsum)) h).comp
        (f.typeABoxTensorHom hMu hι h (Or.inl (isLeftBounded_identity hd hι hιι hsum))) := by
    rw [typeABoxTensorOfSelf, typeABoxTensorToSelf, UngradedAInfinityRightModuleHom.comp_assoc,
      ← UngradedAInfinityRightModuleHom.comp_assoc _ (f.typeABoxTensorHom _ _ _ _),
      ofLinearMap_comp_ofLinearMap_eq_id _ _ (LinearEquiv.symm_apply_apply _),
      UngradedAInfinityRightModuleHom.id_comp]
  rw [he]
  exact nonempty_homotopy_comp_typeABoxTensorHom_id hMu hι h _ hιι hd f H

/-- **`M → M ⊠_I P → M` is homotopic to the identity** when `f ∘ g` is homotopic to the identity
of `[I]`. -/
theorem nonempty_homotopy_typeABoxTensorToSelf_comp_typeABoxTensorOfSelf
    {f : TypeDAHom P (identity ι hd hι hιι hsum)} {g : TypeDAHom (identity ι hd hι hιι hsum) P}
    (H : (f.comp g hd).Homotopy (id (identity ι hd hι hιι hsum) hιι hι)) :
    Nonempty (((f.typeABoxTensorToSelf hd hι hιι hsum hMu hιo hM1 h).comp
        (g.typeABoxTensorOfSelf hd hι hιι hsum hMu hιo hM1 h)).Homotopy
      (UngradedAInfinityRightModuleHom.id Mm)) := by
  have hI := Or.inl (b := ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (isLeftBounded_identity hd hι hιι hsum)
  obtain ⟨H'⟩ := nonempty_homotopy_comp_typeABoxTensorHom_id hMu hι hI h hιι hd g H
  -- Conjugate the homotopy on `M ⊠_I [I]` with the strict isomorphism `M ⊠_I [I] ≃ M`.
  let e := typeABoxTensorIdentityEquiv hd hι hιι hsum hMu hιo hM1
  have K := (H'.compLeft (UngradedAInfinityRightModuleHom.ofLinearMap Mm _ e.symm.toLinearMap
      (typeABoxTensorIdentityEquiv_symm_act hd hι hιι hsum hMu hιo hM1))).compRight
    (UngradedAInfinityRightModuleHom.ofLinearMap _ Mm e.toLinearMap
      (typeABoxTensorIdentityEquiv_act hd hι hιι hsum hMu hιo hM1))
  rw [UngradedAInfinityRightModuleHom.id_comp,
    ofLinearMap_comp_ofLinearMap_eq_id _ _ (LinearEquiv.apply_symm_apply _)] at K
  rw [typeABoxTensorToSelf, typeABoxTensorOfSelf]
  simpa only [UngradedAInfinityRightModuleHom.comp_assoc] using Nonempty.intro K

end TypeDAHom

end TauCeti
