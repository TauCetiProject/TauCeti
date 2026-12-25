/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded
import TauCeti.LinearAlgebra.Multilinear.Restrict

/-!
# Restricting morphisms of ungraded `A∞` right modules to submodules

If submodules `P ⊆ M` and `P' ⊆ M'` carry module structures whose operations are those of `M` and
`M'`, such as the restricted modules (`TauCeti.UngradedAInfinityRightModule.restrict`), a morphism
(`TauCeti.UngradedAInfinityRightModuleHom`) whose components send `P` into `P'` restricts to a
morphism between them (`TauCeti.UngradedAInfinityRightModuleHom.restrict`), compatibly with
identities and composites, and likewise for homotopies
(`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.restrict`), including homotopies out of a
composite, read as homotopies out of the composite of the restrictions
(`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.restrictComp`). This is how the morphisms
induced on box tensor products pass to the box tensor products over the idempotents
(`TauCeti.LowDimTopology.Bordered.TypeAA.TensorHom`).

## Main definitions

* `TauCeti.UngradedAInfinityRightModuleHom.restrict` and
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.restrict`: the restrictions of a morphism and
  of a homotopy to submodules preserved by the components.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.restrictComp`: the restriction of a homotopy
  out of a composite, as a homotopy out of the composite of the restrictions.

## Main results

* `TauCeti.UngradedAInfinityRightModuleHom.restrict_id` and
  `TauCeti.UngradedAInfinityRightModuleHom.restrict_comp`: restriction preserves identities and
  composites.
* `TauCeti.UngradedAInfinityRightModuleHom.comp_map_mem`: the components of a composite preserve
  submodules preserved by those of its factors.
-/

public section

open Finset

namespace TauCeti

namespace UngradedAInfinityRightModuleHom

variable {R A M M' M'' : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M''] {d : A →ₗ[R] A}
  {Mm : UngradedAInfinityRightModule d M}
  {Mm' : UngradedAInfinityRightModule d M'} {Mm'' : UngradedAInfinityRightModule d M''}
  {P : Submodule R M} {P' : Submodule R M'} {P'' : Submodule R M''}
  {Pm : UngradedAInfinityRightModule d P} {Pm' : UngradedAInfinityRightModule d P'}
  {Pm'' : UngradedAInfinityRightModule d P''}
  (hPm : ∀ n (a : Fin n → A) (m : P), (Pm.act n a m : M) = Mm.act n a m)
  (hPm' : ∀ n (a : Fin n → A) (m : P'), (Pm'.act n a m : M') = Mm'.act n a m)
  (hPm'' : ∀ n (a : Fin n → A) (m : P''), (Pm''.act n a m : M'') = Mm''.act n a m)

include hPm hPm' in
/-- The relation of length `n` of a restricted family, read in `M'`, is the relation of the
family at an element of `P`. -/
private theorem coe_restrictLinearMap_stasheff
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    (hφ : ∀ n (a : Fin n → A), ∀ m ∈ P, φ n a m ∈ P') (n : ℕ) (a : Fin n → A) (m : P) :
    ((∑ k : Fin (n + 1), (φ (n - k)).restrictLinearMap (hφ _)
        (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (Pm.act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
      ∑ k : Fin (n + 1), Pm'.act (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        ((φ k).restrictLinearMap (hφ k)
          (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
      ungradedStasheffDiff (fun k => (φ k).restrictLinearMap (hφ k)) d n a m +
      ungradedStasheffMul (fun k => (φ k).restrictLinearMap (hφ k)) n a m : P') : M') =
    ∑ k : Fin (n + 1), φ (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (Mm.act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
      ∑ k : Fin (n + 1), Mm'.act (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (φ k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
      ungradedStasheffDiff φ d n a m + ungradedStasheffMul φ n a m := by
  cases n with
  | zero => simp [ungradedStasheffDiff_apply, hPm, hPm']
  | succ n => simp [ungradedStasheffDiff_apply, ungradedStasheffMul_succ_apply, hPm, hPm']

/-- **The restriction of a morphism to submodules.** Let `P ⊆ M` and `P' ⊆ M'` carry `A∞` module
structures whose operations are those of `M` and `M'`, such as the restrictions
`TauCeti.UngradedAInfinityRightModule.restrict` to submodules preserved by the operations. If
every component of `f` sends `P` into `P'`, the components of `f` restricted to `P` form a
morphism between these modules. -/
noncomputable def restrict (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P') :
    UngradedAInfinityRightModuleHom Pm Pm' where
  map n := (f.map n).restrictLinearMap (hf n)
  stasheff n a m := Subtype.ext <| by
    rw [coe_restrictLinearMap_stasheff hPm hPm', f.stasheff, ZeroMemClass.coe_zero]

/-- The components of the restriction of `f` are those of `f`. -/
@[simp]
theorem coe_restrict_map_apply (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P') (n : ℕ) (a : Fin n → A) (m : P) :
    ((f.restrict hPm hPm' hf).map n a m : M') = f.map n a m :=
  (f.map n).coe_restrictLinearMap_apply (hf n) a m

/-- The restriction of the identity morphism is the identity morphism. -/
@[simp]
theorem restrict_id [CharP R 2] (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, (id Mm).map n a m ∈ P) :
    (id Mm).restrict hPm hPm hf = id Pm := by
  ext n a m
  cases n <;> simp

/-- The restriction of a composite is the composite of the restrictions. -/
theorem restrict_comp [CharP R 2] (g : UngradedAInfinityRightModuleHom Mm' Mm'')
    (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hg : ∀ n (a : Fin n → A), ∀ m ∈ P', g.map n a m ∈ P'')
    (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P')
    (hgf : ∀ n (a : Fin n → A), ∀ m ∈ P, (g.comp f).map n a m ∈ P'') :
    (g.comp f).restrict hPm hPm'' hgf =
      (g.restrict hPm' hPm'' hg).comp (f.restrict hPm hPm' hf) := by
  ext n a m
  simp [comp_map_apply]

/-- The restriction of a strictly unital morphism is strictly unital. -/
theorem IsStrictlyUnital.restrict {S : Type*} {ι : S → A}
    {f : UngradedAInfinityRightModuleHom Mm Mm'} (hf : f.IsStrictlyUnital ι)
    (hfP : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P') :
    (f.restrict hPm hPm' hfP).IsStrictlyUnital ι := isStrictlyUnital_iff.mpr fun _ _ _ _ hi =>
  LinearMap.ext fun _ => Subtype.ext (by simp [hf.map_eq_zero hi])

/-- **The restriction of a homotopy to submodules.** If every component of the homotopy `H`
between `f` and `g` sends `P` into `P'`, its components restricted to `P` form a homotopy between
the restrictions of `f` and `g`. -/
noncomputable def Homotopy.restrict {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (H : Homotopy f g) (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P')
    (hg : ∀ n (a : Fin n → A), ∀ m ∈ P, g.map n a m ∈ P')
    (hH : ∀ n (a : Fin n → A), ∀ m ∈ P, H.map n a m ∈ P') :
    Homotopy (f.restrict hPm hPm' hf) (g.restrict hPm hPm' hg) where
  map n := (H.map n).restrictLinearMap (hH n)
  stasheff n a m := Subtype.ext <| by
    rw [coe_restrictLinearMap_stasheff hPm hPm', H.stasheff, Submodule.coe_add,
      coe_restrict_map_apply, coe_restrict_map_apply]

/-- The components of the restriction of `H` are those of `H`. -/
@[simp]
theorem Homotopy.coe_restrict_map_apply {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (H : Homotopy f g) (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P')
    (hg : ∀ n (a : Fin n → A), ∀ m ∈ P, g.map n a m ∈ P')
    (hH : ∀ n (a : Fin n → A), ∀ m ∈ P, H.map n a m ∈ P') (n : ℕ) (a : Fin n → A) (m : P) :
    ((H.restrict hPm hPm' hf hg hH).map n a m : M') = H.map n a m :=
  (H.map n).coe_restrictLinearMap_apply (hH n) a m

/-- The components of a composite of morphisms sending `P` into `P'` and `P'` into `P''` send `P`
into `P''`. -/
theorem comp_map_mem [CharP R 2] {g : UngradedAInfinityRightModuleHom Mm' Mm''}
    {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hg : ∀ n (a : Fin n → A), ∀ m ∈ P', g.map n a m ∈ P'')
    (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P') (n : ℕ) (a : Fin n → A) {m : M}
    (hm : m ∈ P) : (g.comp f).map n a m ∈ P'' := by
  rw [comp_map_apply]
  exact sum_mem fun k _ => hg _ _ _ (hf _ _ _ hm)

/-- **The restriction of a homotopy out of a composite.** If the components of `f`, `g`, `k` and of
the homotopy `H` between `g ∘ f` and `k` preserve the submodules, the restriction of `H` is a
homotopy between the composite of the restrictions of `f` and `g` and the restriction of `k`
(`TauCeti.UngradedAInfinityRightModuleHom.restrict_comp`). -/
noncomputable def Homotopy.restrictComp [CharP R 2] {g : UngradedAInfinityRightModuleHom Mm' Mm''}
    {f : UngradedAInfinityRightModuleHom Mm Mm'} {k : UngradedAInfinityRightModuleHom Mm Mm''}
    (H : Homotopy (g.comp f) k) (hg : ∀ n (a : Fin n → A), ∀ m ∈ P', g.map n a m ∈ P'')
    (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P')
    (hk : ∀ n (a : Fin n → A), ∀ m ∈ P, k.map n a m ∈ P'')
    (hH : ∀ n (a : Fin n → A), ∀ m ∈ P, H.map n a m ∈ P'') :
    Homotopy ((g.restrict hPm' hPm'' hg).comp (f.restrict hPm hPm' hf)) (k.restrict hPm hPm'' hk) :=
  (ofEq (restrict_comp hPm hPm' hPm'' g f hg hf fun n a _ => comp_map_mem hg hf n a).symm).trans
    (H.restrict hPm hPm'' _ hk hH)

/-- The components of the restriction of a homotopy out of a composite are those of the
homotopy. -/
@[simp]
theorem Homotopy.coe_restrictComp_map_apply [CharP R 2]
    {g : UngradedAInfinityRightModuleHom Mm' Mm''} {f : UngradedAInfinityRightModuleHom Mm Mm'}
    {k : UngradedAInfinityRightModuleHom Mm Mm''} (H : Homotopy (g.comp f) k)
    (hg : ∀ n (a : Fin n → A), ∀ m ∈ P', g.map n a m ∈ P'')
    (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P')
    (hk : ∀ n (a : Fin n → A), ∀ m ∈ P, k.map n a m ∈ P'')
    (hH : ∀ n (a : Fin n → A), ∀ m ∈ P, H.map n a m ∈ P'') (n : ℕ) (a : Fin n → A) (m : P) :
    ((H.restrictComp hPm hPm' hPm'' hg hf hk hH).map n a m : M'') = H.map n a m := by
  simp [restrictComp]

/-- The restriction of a strictly unital homotopy is strictly unital. -/
theorem Homotopy.IsStrictlyUnital.restrict {S : Type*} {ι : S → A}
    {f g : UngradedAInfinityRightModuleHom Mm Mm'} {H : Homotopy f g} (hH : H.IsStrictlyUnital ι)
    (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P')
    (hg : ∀ n (a : Fin n → A), ∀ m ∈ P, g.map n a m ∈ P')
    (hHP : ∀ n (a : Fin n → A), ∀ m ∈ P, H.map n a m ∈ P') :
    (H.restrict hPm hPm' hf hg hHP).IsStrictlyUnital ι :=
  Homotopy.isStrictlyUnital_iff.mpr fun _ _ _ _ hi =>
    LinearMap.ext fun _ => Subtype.ext (by simp [hH.map_eq_zero hi])

end UngradedAInfinityRightModuleHom

end TauCeti
