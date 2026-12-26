/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.TateModule.PadicQuotient
public import TauCeti.GroupTheory.Index.IndexMulCardKer
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.GroupTheory.Index.NSmul

/-!
# `#coker · #ker` for multiplication by `n`

This file computes `Q(f, g) = #(N ⧸ f(M)) · #ker g`, that is `AddMonoidHom.indexMulCardKer`,
when `f` and `g` are multiplication by a natural number. For an isogeny of abelian varieties,
multiplication by a prime is the basic case of this invariant.

## Main results

* `TauCeti.indexMulCardKer_nsmul`: for multiplication by `n` and `M` finitely generated,
  `Q = n ^ rank M · #M[n] · #D[n]`.
* `TauCeti.indexMulCardKer_nsmul_padicQuotient`: for multiplication by a prime power `p ^ m` on a
  finite free `ℤ`-module `M` and on `(ℚ_p ⧸ ℤ_p) ^ ι` with `ι` finite,
  `Q = (p ^ m) ^ (rank M + #ι)`.

## References

* Tim Dokchitser and Vladimir Dokchitser, *On the Birch–Swinnerton-Dyer quotients modulo
  squares*, Annals of Mathematics 172 (2010), 567–596, Definition 4.1 and Lemma 4.2 (1)–(3).
-/

public section

namespace TauCeti

/-- The kernel of multiplication by `n` is the `n`-torsion subgroup. -/
private theorem ker_nsmul_eq_torsionBy (G : Type*) [AddCommGroup G] (n : ℕ) :
    (nsmulAddMonoidHom (α := G) n).ker = AddSubgroup.torsionBy G (n : ℤ) := by
  ext x
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, AddSubgroup.torsionBy.nsmul_iff]

/-- **`Q` of multiplication by `n`.** On a finitely generated abelian group `M` and an abelian
group `D` it is `n ^ rank M · #M[n] · #D[n]`. -/
theorem indexMulCardKer_nsmul (M D : Type*) [AddCommGroup M] [AddGroup.FG M] [AddCommGroup D]
    (n : ℕ) :
    (nsmulAddMonoidHom (α := M) n).indexMulCardKer (nsmulAddMonoidHom (α := D) n) =
      n ^ Module.finrank ℤ M * Nat.card (AddSubgroup.torsionBy M (n : ℤ)) *
        Nat.card (AddSubgroup.torsionBy D (n : ℤ)) := by
  rw [AddMonoidHom.indexMulCardKer_def, AddSubgroup.index_range_nsmul_of_fg,
    ker_nsmul_eq_torsionBy M, ker_nsmul_eq_torsionBy D]

/-- **`Q` of multiplication by a prime power `p ^ m`** on a finite free `ℤ`-module `M` and on
`(ℚ_p ⧸ ℤ_p) ^ ι` with `ι` finite is `(p ^ m) ^ (rank M + #ι)`. -/
theorem indexMulCardKer_nsmul_padicQuotient (M ι : Type*) [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] [Finite ι] (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (nsmulAddMonoidHom (α := M) (p ^ m)).indexMulCardKer
      (nsmulAddMonoidHom (α := ι → ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) (p ^ m)) =
      (p ^ m) ^ (Module.finrank ℤ M + Nat.card ι) := by
  have h := TateModule.natCard_tateModuleLevel_padicQuotient p m
  simp only [TateModuleLevel] at h
  rw [AddMonoidHom.indexMulCardKer_def, AddSubgroup.index_range_nsmul, ker_nsmul_eq_torsionBy,
    pow_add, Nat.card_congr (AddSubgroup.torsionByPiEquiv
      (fun _ : ι ↦ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) _).toEquiv, Nat.card_fun, h]

end TauCeti
