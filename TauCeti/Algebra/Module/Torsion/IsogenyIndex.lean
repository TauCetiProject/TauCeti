/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.IndexNSmul
public import TauCeti.Algebra.Module.Torsion.TateModule.PadicQuotient
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.GroupTheory.Index.Comap

/-!
# The isogeny index of a pair of maps

For additive maps `f : M →+ N` and `g : D →+ E` of abelian groups, the *isogeny index* is

`Q(f, g) = #(N ⧸ f(M)) · #ker g`.

For an isogeny `φ : A → B` of abelian varieties over a number field, `f` is the map of the
Mordell–Weil groups modulo torsion and `g` is the map of the divisible parts of the
Tate–Shafarevich groups. An infinite cokernel or kernel counts as `0`.

## Main results

* `AddMonoidHom.isogenyIndex_id`: `Q(id, id) = 1`.
* `AddMonoidHom.isogenyIndex_comp`: `Q(f' ∘ f, g' ∘ g) = Q(f', g') · Q(f, g)` when `f'` is
  injective and `g` is surjective.
* `AddMonoidHom.isogenyIndex_prodMap`: `Q(f × f', g × g') = Q(f, g) · Q(f', g')`.
* `TauCeti.isogenyIndex_nsmul`: for multiplication by `n` and `M` free and finite over `ℤ`,
  `Q = n ^ rank M · #D[n]`.
* `TauCeti.isogenyIndex_nsmul_padicQuotient`: for multiplication by a prime `p` on `M` and on
  `(ℚ_p ⧸ ℤ_p) ^ ι`, `Q = p ^ (rank M + #ι)`.

## References

* Tim Dokchitser and Vladimir Dokchitser, *On the Birch–Swinnerton-Dyer quotients modulo
  squares*, Annals of Mathematics 172 (2010), 567–596, Definition 4.1 and Lemma 4.2 (1)–(3).
-/

public section

namespace AddMonoidHom

variable {M N P D E F : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]

/-- The isogeny index `#(N ⧸ f(M)) · #ker g` of `f : M →+ N` and `g : D →+ E`. An infinite
cokernel or kernel counts as `0`. -/
noncomputable def isogenyIndex (f : M →+ N) (g : D →+ E) : ℕ :=
  f.range.index * Nat.card g.ker

/-- The isogeny index of the two identity maps is `1`. -/
@[simp]
theorem isogenyIndex_id : (AddMonoidHom.id M).isogenyIndex (AddMonoidHom.id D) = 1 := by
  unfold isogenyIndex
  rw [range_eq_top_of_surjective _ Function.surjective_id, AddSubgroup.index_top, ker_id,
    AddSubgroup.card_bot, mul_one]

/-- **The isogeny index is multiplicative under composition**, when the outer map `f'` is
injective and the inner map `g` is surjective. -/
theorem isogenyIndex_comp (f : M →+ N) {f' : N →+ P} (g : D →+ E) (g' : E →+ F)
    (hf' : Function.Injective f') (hg : Function.Surjective g) :
    (f'.comp f).isogenyIndex (g'.comp g) = f'.isogenyIndex g' * f.isogenyIndex g := by
  unfold isogenyIndex
  rw [range_comp, AddSubgroup.index_map_of_injective _ hf', ← comap_ker,
    AddSubgroup.natCard_comap_of_le_range g'.ker g
      (by rw [range_eq_top_of_surjective _ hg]; exact le_top)]
  ring

/-- **The isogeny index is multiplicative under products.** -/
theorem isogenyIndex_prodMap {M' N' D' E' : Type*} [AddCommGroup M'] [AddCommGroup N']
    [AddCommGroup D'] [AddCommGroup E'] (f : M →+ N) (f' : M' →+ N') (g : D →+ E)
    (g' : D' →+ E') :
    (f.prodMap f').isogenyIndex (g.prodMap g') = f.isogenyIndex g * f'.isogenyIndex g' := by
  unfold isogenyIndex
  rw [AddMonoidHom.range_prodMap, AddSubgroup.index_prod, ker_prodMap,
    Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod]
  ring

end AddMonoidHom

namespace TauCeti

/-- **The isogeny index of multiplication by `n`.** On a free finite `ℤ`-module `M` and an
abelian group `D` it is `n ^ rank M · #D[n]`. -/
theorem isogenyIndex_nsmul (M D : Type*) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    [AddCommGroup D] (n : ℕ) :
    (nsmulAddMonoidHom (α := M) n).isogenyIndex (nsmulAddMonoidHom (α := D) n) =
      n ^ Module.finrank ℤ M * Nat.card (AddSubgroup.torsionBy D (n : ℤ)) := by
  rw [AddMonoidHom.isogenyIndex, AddSubgroup.index_range_nsmul]
  congr 1
  exact TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy D n

/-- **The isogeny index of multiplication by a prime `p`** on a free finite `ℤ`-module `M` and
on `(ℚ_p ⧸ ℤ_p) ^ ι` is `p ^ (rank M + #ι)`. -/
theorem isogenyIndex_nsmul_padicQuotient (p : ℕ) [Fact p.Prime] (M ι : Type*) [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Finite ι] :
    (nsmulAddMonoidHom (α := M) p).isogenyIndex
      (nsmulAddMonoidHom (α := ι → ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) p) =
      p ^ (Module.finrank ℤ M + Nat.card ι) := by
  have h := TateModule.natCard_tateModuleLevel_padicQuotient p 1
  simp only [TateModuleLevel, pow_one] at h
  rw [isogenyIndex_nsmul, pow_add, Nat.card_congr (AddSubgroup.torsionByPiEquiv
      (fun _ : ι ↦ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) _).toEquiv, Nat.card_fun, h]

end TauCeti
