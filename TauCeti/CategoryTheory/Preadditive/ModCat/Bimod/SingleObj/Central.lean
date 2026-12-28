/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Central
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.SingleObj.Basic

/-!
# Central bimodules over one-object categories

For algebras `A` and `B` over a commutative semiring `R`, the bimodule `singleObjOf A B M` over the
one-object categories given by an `(A, B)`-bimodule `M` is `R`-central
(`TauCeti.ModCat.Bimod.IsCentral`) exactly when the two actions of `R` on `M`, through `A` and
through `Bᵐᵒᵖ`, agree. Conversely every `R`-central bimodule over the one-object categories is
isomorphic to `singleObjOf A B M` for an `R`-central `(A, B)`-bimodule `M`, that is, one with an
`R`-module structure for which both actions are `R`-linear.

## Main results

* `TauCeti.ModCat.Bimod.isCentral_singleObjOf_iff`: `singleObjOf A B M` is `R`-central exactly
  when `algebraMap R A r` and `op (algebraMap R B r)` act in the same way on `M`.
* `TauCeti.ModCat.Bimod.isCentral_singleObjOf`: the bimodule given by an `R`-central
  `(A, B)`-bimodule is `R`-central.
* `TauCeti.ModCat.Bimod.exists_singleObjOf_iso_of_isCentral`: every `R`-central bimodule over
  `SingleObj Aᵐᵒᵖ` and `SingleObj Bᵐᵒᵖ` is isomorphic to `singleObjOf A B M` for an `R`-central
  `(A, B)`-bimodule `M`.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.ModCat.Bimod

universe u t v

variable (R : Type*) [CommSemiring R] {A : Type u} [Ring A] [Algebra R A] {B : Type t} [Ring B]
  [Algebra R B] (M : Type v) [AddCommGroup M] [Module A M] [Module Bᵐᵒᵖ M]
  [SMulCommClass A Bᵐᵒᵖ M]

/-- The bimodule over one-object categories given by an `(A, B)`-bimodule `M` is `R`-central
exactly when each `r : R` acts on `M` in the same way through `A` and through `Bᵐᵒᵖ`. -/
theorem isCentral_singleObjOf_iff :
    (singleObjOf A B M).IsCentral R ↔
      ∀ (r : R) (m : M), algebraMap R A r • m = MulOpposite.op (algebraMap R B r) • m := by
  -- The scalar `r • 𝟙` of either one-object category is the image of `r` under `algebraMap`.
  -- Both identities hold by definition of the morphisms of `SingleObj` and of their scalars.
  have hA (r : R) : r • 𝟙 (SingleObj.star Aᵐᵒᵖ) = MulOpposite.op (algebraMap R A r) := by
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have hB (r : R) : r • 𝟙 (op (SingleObj.star Bᵐᵒᵖ)) = Quiver.Hom.op (X := SingleObj.star Bᵐᵒᵖ)
      (Y := SingleObj.star Bᵐᵒᵖ) (MulOpposite.op (algebraMap R B r)) := by
    rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, MulOpposite.op_one]
    rfl
  rw [isCentral_iff_obj_map_tmul]
  refine ⟨fun h r m ↦ ?_, fun h d c r ↦ ?_⟩
  · have := ConcreteCategory.congr_hom (h (SingleObj.star _) (op (SingleObj.star _)) r) m
    rwa [hA, hB, singleObjOf_obj_map_tmul_id_apply, singleObjOf_obj_map_id_tmul_apply] at this
  · -- Each one-object category has only the object `SingleObj.star`.
    obtain rfl : d = SingleObj.star _ := rfl
    obtain rfl : c = op (SingleObj.star _) := rfl
    rw [hA, hB]
    ext m
    exact (singleObjOf_obj_map_tmul_id_apply A B M _ m).trans
      ((h r m).trans (singleObjOf_obj_map_id_tmul_apply A B M _ m).symm)

/-- The bimodule over one-object categories given by an `R`-central `(A, B)`-bimodule is
`R`-central. -/
theorem isCentral_singleObjOf [Module R M] [IsScalarTower R A M] [IsScalarTower R Bᵐᵒᵖ M] :
    (singleObjOf A B M).IsCentral R :=
  (isCentral_singleObjOf_iff R M).2 fun r m ↦ by
    rw [algebraMap_smul, ← MulOpposite.algebraMap_apply, algebraMap_smul]

/-- **Central bimodules over one-object categories come from `R`-central bimodules.** Every
`R`-central bimodule over `SingleObj Aᵐᵒᵖ` and `SingleObj Bᵐᵒᵖ` is isomorphic to `singleObjOf A B M`
for an `(A, B)`-bimodule `M` with an `R`-module structure for which both actions are
`R`-linear. -/
theorem exists_singleObjOf_iso_of_isCentral {X : Bimod.{v} (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ)}
    (hX : X.IsCentral R) :
    ∃ (M : Type v) (_ : AddCommGroup M) (_ : Module R M) (_ : Module A M) (_ : Module Bᵐᵒᵖ M)
      (_ : IsScalarTower R A M) (_ : IsScalarTower R Bᵐᵒᵖ M) (_ : SMulCommClass A Bᵐᵒᵖ M),
      Nonempty (singleObjOf A B M ≅ X) := by
  obtain ⟨M, _, _, _, _, ⟨φ⟩⟩ := exists_singleObjOf_iso X
  -- `R` acts through `A`; centrality says that it then also acts through `Bᵐᵒᵖ`.
  have h := (isCentral_singleObjOf_iff R M).1 (hX.of_iso φ.symm)
  let _ : Module R M := Module.compHom M (algebraMap R A)
  -- By definition of `Module.compHom`, `r` acts on `M` by `algebraMap R A r`.
  have hR (r : R) (m : M) : r • m = algebraMap R A r • m := rfl
  have hA : IsScalarTower R A M := ⟨fun r a m ↦ by
    rw [hR, Algebra.smul_def, mul_smul]⟩
  have hB : IsScalarTower R Bᵐᵒᵖ M := ⟨fun r b m ↦ by
    rw [hR, Algebra.smul_def, mul_smul, MulOpposite.algebraMap_apply, h]⟩
  exact ⟨M, _, _, _, _, hA, hB, _, ⟨φ⟩⟩

end TauCeti.ModCat.Bimod
