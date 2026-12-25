/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Enough projectives for finite-dimensional modules over a finite-dimensional algebra

Let `H` be an algebra over a field `k` that is finite-dimensional over `k`. A finite-dimensional
`H`-module `M` is finitely generated over `H`, so it is a quotient of a finite free module
`Hⁿ`, which is again finite-dimensional over `k`. A module-theoretically projective object of
`FiniteHopfModuleCat k H` is categorically projective
(`TauCeti.FiniteHopfModuleCat.projective_of_moduleProjective`). Conversely, when `H` is
finite-dimensional over `k`, every categorically projective object is projective as an `H`-module
(`TauCeti.FiniteHopfModuleCat.moduleProjective_of_projective`). Hence these notions agree and
`FiniteHopfModuleCat k H` has enough projectives
(`TauCeti.FiniteHopfModuleCat.enoughProjectives`).

The finite-free-cover construction follows `FGModuleCat.enoughProjectives` in
`TauCeti.Algebra.Category.FGModuleCat.Projective`, adapted to the full subcategory of
finite-dimensional modules.

No Hopf structure is used, only the algebra structure, as for the abelian structure of
`FiniteHopfModuleCat k H`.
-/

public section

open CategoryTheory

namespace TauCeti

namespace FiniteHopfModuleCat

universe u v w

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Algebra k H]

/-- A finite-dimensional module that is projective over `H` is a projective object of
`FiniteHopfModuleCat k H`. -/
theorem projective_of_moduleProjective (M : FiniteHopfModuleCat k H)
    [Module.Projective H M] : Projective M := by
  apply (toHopfModuleCat k H).projective_of_map_projective
  exact @ModuleCat.projective_of_categoryTheory_projective H _ M.obj
    (inferInstanceAs (Module.Projective H M))

/-- A finite-dimensional module that is projective over `H`, bundled using `ofShrink`, is a
projective object. -/
theorem projective_ofShrink_of_projective (V : Type w) [AddCommGroup V] [Module k V] [Module H V]
    [IsScalarTower k H V] [Module.Finite k V] [Module.Projective H V] :
    Projective (ofShrink k H V) := by
  let _ : Module.Projective H (ofShrink k H V) :=
    Module.Projective.of_equiv (ofShrinkEquiv k H V).symm
  exact projective_of_moduleProjective _

variable (k H) [Module.Finite k H]

/-- A finite free cover of a finite-dimensional module. This is kept private because consumers
should use the resulting projectivity criterion and enough-projectives instance. -/
private noncomputable def finiteFreeCover (M : FiniteHopfModuleCat k H) :
    Σ n : ℕ, { f : ofShrink k H (Fin n → H) ⟶ M // Epi f } := by
  have : Module.Finite H M := Module.Finite.of_restrictScalars_finite k H M
  let n := (Module.Finite.exists_fin' H M).choose
  let f := (Module.Finite.exists_fin' H M).choose_spec.choose
  have hf : Function.Surjective f := (Module.Finite.exists_fin' H M).choose_spec.choose_spec
  let f' : ofShrink k H (Fin n → H) ⟶ M := ObjectProperty.homMk
    (ModuleCat.ofHom (f ∘ₗ (ofShrinkEquiv k H (Fin n → H)).toLinearMap))
  have : Epi f' := (epi_iff_surjective _).2
    (hf.comp (ofShrinkEquiv k H (Fin n → H)).surjective)
  exact ⟨n, f', inferInstance⟩

/-- A projective object of `FiniteHopfModuleCat k H` is projective as an `H`-module. -/
theorem moduleProjective_of_projective (M : FiniteHopfModuleCat k H) [Projective M] :
    Module.Projective H M := by
  let C := finiteFreeCover k H M
  let p := C.2.val
  let _ : Epi p := C.2.property
  let s := Projective.factorThru (𝟙 M) p
  have hs : s ≫ p = 𝟙 M := Projective.factorThru_comp _ _
  let _ : Module.Free H (ofShrink k H (Fin C.1 → H)) :=
    Module.Free.of_equiv (ofShrinkEquiv k H (Fin C.1 → H)).symm
  apply Module.Projective.of_split s.hom.hom p.hom.hom
  rw [← hom_hom_comp, hs, hom_hom_id]

variable {k H}

/-- A finite-dimensional module over a finite-dimensional algebra is a projective object exactly
when it is projective as a module. -/
theorem projective_iff_moduleProjective {M : FiniteHopfModuleCat k H} :
    Projective M ↔ Module.Projective H M :=
  ⟨fun _ ↦ moduleProjective_of_projective k H M,
    fun _ ↦ projective_of_moduleProjective M⟩

variable (k H)

/-- Finite-dimensional modules over a finite-dimensional algebra have enough projectives. -/
instance enoughProjectives : EnoughProjectives (FiniteHopfModuleCat k H) where
  presentation M := by
    let C := finiteFreeCover k H M
    let _ : Module.Free H (ofShrink k H (Fin C.1 → H)) :=
      Module.Free.of_equiv (ofShrinkEquiv k H (Fin C.1 → H)).symm
    exact ⟨{
      p := ofShrink k H (Fin C.1 → H)
      projective := projective_of_moduleProjective _
      f := C.2.val
      epi := C.2.property }⟩

end FiniteHopfModuleCat

end TauCeti
