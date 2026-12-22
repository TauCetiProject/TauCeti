/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.LabelTorus
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.TorusLift

/-!
# The torus character of a label descends to the base-changed label character

Let `k ⊆ k'` be finite fields, `K` a field containing `k'`, `T : MulChar K ℂ`, and `P ∈ k[X]`
irreducible of degree `r` with `P(0) ≠ 0` and a root `x ∈ K`. Put
`θ_x = T.thetaChar (|k| ^ r - 1) x`, the character with which Green's function `τ_P` is formed.

The main result, `TauCeti.HallAlgebra.exists_character_descendsTo_greenCuspidal_labelChar`, is
a character `Φ` of `E_r = GL_r(k') ⋊ Gal(k'/k)` that descends over `k` to `C_{θ_x} · μ` and over
`k'` to `(-1) ^ r Ξ_{P'} · μ`, where `Ξ_{P'}` is the label character of the image `P'` of `P` in
`k'[X]` and `μ` is the Möbius function of the Hall algebra.

`Φ` is the character induced from the norm character of the torus `(k' ⊗_k L)ˣ ⋊ Gal(k'/k)`,
`L = k[X]/(P)`, along the evaluation `φ : k' ⊗_k L → K`, `c ⊗ b ↦ c · b(x)`
(`TauCeti.HallAlgebra.exists_torus_induced_descendsTo`). It descends over `k` to `C_{θ_x} · μ`, and
it descends over `k'` to every class function whose inner products are the torus means of the norm
character. The torus identity for the base-changed label character
(`TauCeti.HallAlgebra.rankInner_labelChar_map_fun_mul_moebius_eq_expect`) shows that
`(-1) ^ r Ξ_{P'} · μ` is such a class function.

In Shintani lifting of Green's characters of labels in prime degree, this produces, for each
irreducible factor `P` of a label, a true character of `E_r` lifting `C_{θ_x} · μ` from `k` to
`(-1) ^ r Ξ_{P'} · μ` over `k'`.

## Main results

* `TauCeti.HallAlgebra.exists_character_descendsTo_greenCuspidal_labelChar`: the character of `E_r`
  descending to `C_{θ_x} · μ` over `k` and to `(-1) ^ r Ξ_{P'} · μ` over `k'`.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan **28** (1976), 396–414.
* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. **80**
  (1955), 402–447.
* The statement follows `New.exists_isChar_descendsTo_labelChar` in
  `src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean` of the folder `grh` of
  https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
  (Apache 2.0, Copyright 2026 Anthropic PBC); here it is assembled from the torus-induced character
  and the torus identity for the base-changed label character already in Tau Ceti.
-/

public section

namespace TauCeti.HallAlgebra

open scoped TensorProduct
open Polynomial

/-- **The torus character descends to the label character.** Let `P ∈ k[X]` be irreducible of
degree `r` with `P(0) ≠ 0` and a root `x ∈ K`, and let `θ_x = T.thetaChar (|k| ^ r - 1) x`. There
is a character `Φ` of `GL_r(k') ⋊ Gal(k'/k)` that descends over `k` to `C_{θ_x} · μ` and over `k'`
to `(-1) ^ r Ξ_{P'} · μ`, where `P'` is the image of `P` in `k'[X]`. -/
theorem exists_character_descendsTo_greenCuspidal_labelChar {k k' K : Type*} [Field k] [Finite k]
    [Field k'] [Finite k'] [Algebra k k'] [Field K] [Algebra k K] [Algebra k' K]
    [IsScalarTower k k' K] (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P)
    (hP0 : P.coeff 0 ≠ 0) {x : K} (hx : aeval x P = 0) :
    ∃ Φ ∈ Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' (Fin P.natDegree)) → _),
      DescendsTo Φ (fun c ↦ greenCuspidal (k := k) K
        (T.thetaChar (Nat.card k ^ P.natDegree - 1) x) c * moebius c) ∧
      DescendsTo Φ (fun c ↦
        (-1) ^ P.natDegree * labelChar (k := k') T (P.map (algebraMap k k')) c * moebius c) := by
  have := Fintype.ofFinite k'
  have : DecidableEq k' := Classical.decEq _
  have : Fact (Irreducible P) := ⟨hP⟩
  have : Module.Finite k (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite k
  have : Finite (k' ⊗[k] AdjoinRoot P) := Module.finite_of_finite k'
  have := Fintype.ofFinite (k' ⊗[k] AdjoinRoot P)ˣ
  have hrank : Module.finrank k (AdjoinRoot P) = P.natDegree := by
    rw [(AdjoinRoot.powerBasis hP.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  -- The evaluation `k' ⊗_k k[X]/(P) → K`, `c ⊗ b ↦ c · b(x)`.
  let φ : k' ⊗[k] AdjoinRoot P →ₐ[k'] K := Algebra.TensorProduct.lift (Algebra.ofId k' K)
    (AdjoinRoot.liftAlgHom P (Algebra.ofId k K) x (by rwa [aeval_def] at hx))
    fun _ _ ↦ Commute.all _ _
  have hφ : φ (1 ⊗ₜ AdjoinRoot.root P) = x := by
    simpa [φ] using AdjoinRoot.liftAlgHom_root (p := P) (Algebra.ofId k K) x _
  obtain ⟨Φ, hΦ, hdesc, hX⟩ := exists_torus_induced_descendsTo (ι := Fin P.natDegree)
    (by rw [hrank, Fintype.card_fin]) (T.thetaChar (Nat.card k ^ P.natDegree - 1) x) φ
  refine ⟨Φ, hΦ, hdesc, hX _ fun Y ↦ ?_⟩
  rw [Fintype.card_fin, rankInner_labelChar_map_fun_mul_moebius_eq_expect T hP hP0 hrank φ
    (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) Y, hφ]

end TauCeti.HallAlgebra
