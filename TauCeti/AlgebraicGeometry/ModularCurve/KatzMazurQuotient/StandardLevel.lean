/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Representability
public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.GammaOne
public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.NaiveLevel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
import TauCeti.Algebra.Module.ZMod.Exponent
import TauCeti.AlgebraicGeometry.ModularCurve.Ell.Descent
import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.UniversalProperty
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.Topology.Sets.OpenCover

/-!
# The standard level problems as quotients of `[Γ(N)]`

Let `N` be invertible on `B`. A naive `[Γ(N)]`-structure on an elliptic curve `E/S` is a basis
`(P, Q)` of the `N`-torsion, and `GL₂(ℤ/Nℤ)` acts on these bases on the right by the adjugate action
`ModuliProblem.gammaNaiveAction`: the matrix `!![a, b; c, d]` sends `(P, Q)` to
`(dP - bQ, -cP + aQ)`. As a homomorphism `(ℤ/Nℤ)² →* E(S)`, the basis is composed with the adjugate
transpose `adj(g)ᵀ` of the matrix `g`.

The other level problems remember only a part of a basis, and each of them is the quotient of
`[Γ(N)]` by the subgroup of matrices preserving that part (Katz–Mazur, 7.4.2):

* for `N = d * k`, the map `(P, Q) ↦ (kP, kQ)` exhibits `[Γ(d)]` as the quotient by the matrices
  congruent to the identity modulo `d` (`ModuliProblem.isFppfQuotient_gammaNaiveMul`);
* the map `(P, Q) ↦ Q` exhibits `[Γ₁(N)]` as the quotient by the matrices `!![1, b; 0, d]`
  (`ModuliProblem.isFppfQuotient_gammaNaiveToGammaOneNaive` and
  `ModuliProblem.isFppfQuotient_gammaNaiveToGammaOne`);
* for a subgroup `H` of `(ℤ/Nℤ)ˣ`, the map from `(P, Q)` to the class of `Q` exhibits `[Γ₁(N)]/H` as
  the quotient by the upper triangular matrices whose first diagonal entry lies in `H`
  (`ModuliProblem.isFppfQuotient_comp_gammaOneQuotientπ`);
* the map `(P, Q) ↦ ⟨Q⟩` exhibits `[Γ₀(N)]` as the quotient by the upper triangular matrices
  (`ModuliProblem.isFppfQuotient_comp_gammaOneToGammaZero`).

The first two are instances of one statement (`ModuliProblem.isFppfQuotient_naiveLevelMap`). Let
`ψ : A →* (ℤ/Nℤ)²` be an embedding of a group `A`, such that `GL₂(ℤ/Nℤ)` acts transitively on all
such embeddings. If the problem of naive `A`-structures is relatively representable, then it is the
quotient of `[Γ(N)]` by the subgroup of the matrices `g` whose adjugate transpose `adj(g)ᵀ` fixes
`ψ`. The reason is that in the presence of a basis of the `N`-torsion, every naive `A`-structure is
locally on the base a combination of the basis vectors with constant coefficients
(`ModuliProblem.exists_mem_fppfTopology_naiveLevelEquiv_map_eq_comp`), and a basis exists after a
finite étale covering. The last two follow from the second, since `[Γ₁(N)]/H` and `[Γ₀(N)]` are
quotients of `[Γ₁(N)]` by diamond operators, and an upper triangular matrix acts on `Q` through its
first diagonal entry (`ModuliProblem.IsFppfQuotient.gammaNaiveToGammaOne_comp`).

Here a quotient is a quotient for the fppf topology (`ModuliProblem.IsFppfQuotient`). By uniqueness
of quotients, the target of each of these maps is isomorphic to the moduli problem `[Γ(N)]/H`
constructed from the action of the subgroup `H`, compatibly with the projections
(`ModuliProblem.IsFppfQuotient.gammaNaiveQuotientIso`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.IsFppfQuotient.gammaNaiveQuotientIso`: a quotient of
  `[Γ(N)]` by `H` is isomorphic to `[Γ(N)]/H`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.isFppfQuotient_naiveLevelMap`: naive `A`-structures as
  a quotient of `[Γ(N)]`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isFppfQuotient_gammaNaiveMul`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.isFppfQuotient_gammaNaiveToGammaOneNaive`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.isFppfQuotient_gammaNaiveToGammaOne`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.isFppfQuotient_comp_gammaOneQuotientπ` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.isFppfQuotient_comp_gammaOneToGammaZero`: the problems
  `[Γ(d)]`, `[Γ₁(N)]`, `[Γ₁(N)]/H` and `[Γ₀(N)]` as quotients of `[Γ(N)]`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 3.7.1 (level structures where
  `N` is invertible), 7.1 (quotients) and 7.4.2 (the standard level problems as quotients).
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory MonObj AlgebraicGeometry
open Matrix.GeneralLinearGroup (adjugateTranspose adjugateTranspose_adjugateTranspose)

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {N : ℕ}

/-! ### Restriction of full level structures -/

section NaiveLevelMap

variable {A : Type} [Group A]

/-- If `N` is invertible on `B`, then all schemes over `B` are empty or `N ≠ 0`. -/
private theorem isEmpty_base_or_neZero (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (∀ X : EllObj B, IsEmpty X.base) ∨ NeZero N := by
  rcases eq_or_ne N 0 with rfl | hN0
  · exact .inl fun X ↦ ⟨fun x ↦ hN (X.structureMap x) Nat.cast_zero⟩
  · exact .inr ⟨hN0⟩

/-- **Naive structures are locally combinations of a full one.** Let `α` be a naive
`[Γ(N)]`-structure and `β` a naive `A`-structure on `(E/S)`, where `A` is killed by `N ≠ 0`.
Then on a covering of `S` we have `β = α ∘ χ` for embeddings `χ : A →* (ℤ/Nℤ)²`. Each `χ` is
constrained by a point `s` of `S`: the points `β a` and `α (χ a)` meet over `s`. For `N = 0` this
fails, as `α` may then consist of two points of infinite order over a field, and `β` of a point of
order `2`. -/
theorem exists_mem_fppfTopology_naiveLevelEquiv_map_eq_comp [NeZero N] {X : EllObj B}
    (α : (gammaNaive B N).obj (op X)) (β : (naiveLevel B A).obj (op X)) (hA : ∀ a : A, a ^ N = 1) :
    ∃ R ∈ Scheme.fppfTopology X.base, ∀ ⦃Y : EllObj B⦄ (f : Y ⟶ X), R f.base →
      ∃ χ : A →* Multiplicative (ZMod N × ZMod N), Function.Injective χ ∧
        (∃ s, ∀ a, ((naiveLevelEquiv X β).val a).left s =
          ((naiveLevelEquiv X α).val (χ a)).left s) ∧
        (naiveLevelEquiv Y ((naiveLevel B A).map f.op β)).val =
          (naiveLevelEquiv Y ((gammaNaive B N).map f.op α)).val.comp χ := by
  have h (s : X.base) :=
    have : Nonempty X.base := ⟨s⟩
    have := (naiveLevelEquiv X β).property.finite_of_forall_pow_eq_one (NeZero.ne N) hA
    (naiveLevelEquiv X α).property.exists_opens_ι_comp_eq (ψ := (naiveLevelEquiv X β).val)
      (fun a ↦ by rw [← map_pow, hA, map_one]) s
  choose U χ hs hU using h
  refine ⟨_, Scheme.ofArrows_opens_mem_fppfTopology U <|
    (TopologicalSpace.Opens.iSup_eq_top_iff_forall_exists_mem U).2 fun s ↦ ⟨s, hs s⟩,
    fun Y f hf ↦ ?_⟩
  obtain ⟨s, k, hk⟩ := Sieve.ofArrows.exists hf
  have key {Z : Scheme.{u}} {u v : X.base ⟶ Z} (h : (U s).ι ≫ u = (U s).ι ≫ v) : u s = v s := by
    obtain ⟨x, hx⟩ : s ∈ Set.range (U s).ι := by simpa using hs s
    rw [← hx, ← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  have hχ (a : A) : ((naiveLevelEquiv X β).val a).left s =
      ((naiveLevelEquiv X α).val (χ s a)).left s := key (hU s a)
  refine ⟨χ s, fun a b hab ↦ (naiveLevelEquiv X β).property.left_apply_injective s
    ((hχ a).trans (hab ▸ (hχ b).symm)), ⟨s, hχ⟩, MonoidHom.ext fun a ↦ ?_⟩
  simp [EllipticCurveGeom.eq_pointsPullback_iff, EllipticCurveGeom.pointsPullback_left_comp, hk, hU]

variable {ψ : A →* Multiplicative (ZMod N × ZMod N)} (hψ : Function.Injective ψ)

/-- **Full structures with the same restriction are locally conjugate.** Let `N ≠ 0`. If
two naive `[Γ(N)]`-structures on `(E/S)` have the same restriction along `ψ : A →* (ℤ/Nℤ)²`, then on
a covering of `S` one is carried to the other by a matrix `g` whose adjugate transpose `adj(g)ᵀ`
fixes `ψ`. For `N = 0` and `A` trivial this fails: `(2P, 2Q)` is not carried to `(P, Q)` by a matrix
in `GL₂(ℤ)`, if `P` and `Q` are independent points of infinite order over a field. -/
theorem exists_mem_fppfTopology_map_gammaNaiveAction_app_eq [NeZero N] {X : EllObj B}
    (p p' : (gammaNaive B N).obj (op X))
    (h : (naiveLevelMap B ψ hψ).app _ p = (naiveLevelMap B ψ hψ).app _ p') :
    ∃ R ∈ Scheme.fppfTopology X.base, ∀ ⦃Y : EllObj B⦄ (f : Y ⟶ X), R f.base →
      ∃ g : GL (Fin 2) (ZMod N),
        (zmodProdMulAutEquiv N (adjugateTranspose g)).toMonoidHom.comp ψ = ψ ∧
        (gammaNaive B N).map f.op ((gammaNaiveAction B N (.op g)).asIso.hom.app _ p) =
          (gammaNaive B N).map f.op p' := by
  replace h : (naiveLevelEquiv X p).val.comp ψ = (naiveLevelEquiv X p').val.comp ψ := by
    simpa using congrArg (fun α ↦ (naiveLevelEquiv X α).val) h
  obtain ⟨R, hR, H⟩ := exists_mem_fppfTopology_naiveLevelEquiv_map_eq_comp p p'
    Multiplicative.pow_eq_one_of_module_zmod
  refine ⟨R, hR, fun Y f hf ↦ ?_⟩
  obtain ⟨χ, hinj, ⟨s, hs⟩, hχ⟩ := H f hf
  obtain ⟨g, rfl⟩ : ∃ g : GL (Fin 2) (ZMod N), (zmodProdMulAutEquiv N g).toMonoidHom = χ :=
    exists_zmodProdMulAutEquiv_eq hinj
  refine ⟨adjugateTranspose g, ?_, (naiveLevelEquiv Y).injective (Subtype.ext ?_)⟩
  · rw [adjugateTranspose_adjugateTranspose (Fintype.card_fin 2)]
    refine MonoidHom.ext fun a ↦ (naiveLevelEquiv X p).property.left_apply_injective s ?_
    exact (hs (ψ a)).symm.trans congr($(DFunLike.congr_fun h.symm a).left s)
  · rw [hχ, ← NatTrans.naturality_apply, naiveLevelEquiv_gammaNaiveAction_hom_app,
      MulOpposite.unop_op, adjugateTranspose_adjugateTranspose (Fintype.card_fin 2)]

/-- **Naive structures extend locally to full ones.** Let `N` be invertible on `B`, and suppose that
every embedding of `A` into `(ℤ/Nℤ)²` is `ψ` followed by an invertible matrix. Then every naive
`A`-structure on `(E/S)` is, on a covering of `S`, the restriction of a naive `[Γ(N)]`-structure
along `ψ`. -/
theorem exists_mem_fppfTopology_naiveLevelMap_app_eq (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (hext : ∀ χ : A →* Multiplicative (ZMod N × ZMod N), Function.Injective χ →
      ∃ g : GL (Fin 2) (ZMod N), (zmodProdMulAutEquiv N g).toMonoidHom.comp ψ = χ)
    {X : EllObj B} (q : (naiveLevel B A).obj (op X)) :
    ∃ R ∈ Scheme.fppfTopology X.base, ∀ ⦃Y : EllObj B⦄ (f : Y ⟶ X), R f.base →
      ∃ p : (gammaNaive B N).obj (op Y),
        (naiveLevelMap B ψ hψ).app _ p = (naiveLevel B A).map f.op q := by
  rcases isEmpty_base_or_neZero hN with _ | _
  · exact ⟨⊤, GrothendieckTopology.top_mem _ _, fun _ _ _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  -- a full structure exists over the scheme representing `[Γ(N)]`, which is an fppf covering
  let D := gammaNaiveRelRepData (B := B) (N := N)
  let f₀ := X.baseChangeFunctorHom (D.rep X)
  have hcov : Sieve.generate (.singleton f₀.base) ∈ Scheme.fppfTopology X.base := by
    rw [EllObj.baseChangeFunctorHom_base]
    have := (RelRepData.hasProperty_iff _).1
      (hasProperty_flat_gammaNaiveRelRepData (B := B) (N := N)) X
    have := (RelRepData.hasProperty_iff _).1
      (hasProperty_locallyOfFinitePresentation_gammaNaiveRelRepData (B := B) (N := N)) X
    have := (RelRepData.hasProperty_iff _).1 (hasProperty_surjective_gammaNaiveRelRepData hN) X
    exact Precoverage.generate_mem_toGrothendieck (D.rep X).hom.singleton_mem_fppfPrecoverage
  refine EllObj.exists_mem_of_forall_exists hcov fun Y f hf ↦ ?_
  obtain ⟨k, hk⟩ : ∃ k, k ≫ f₀.base = f.base := by
    obtain ⟨_, k, _, ⟨⟩, hk⟩ := hf
    exact ⟨k, hk⟩
  let p := (gammaNaive B N).map (EllObj.Hom.lift f₀ f k hk).op (D.universal X)
  obtain ⟨R, hR, H⟩ := exists_mem_fppfTopology_naiveLevelEquiv_map_eq_comp p
    ((naiveLevel B A).map f.op q) fun a ↦ hψ (by
      rw [map_pow, Multiplicative.pow_eq_one_of_module_zmod, map_one])
  refine ⟨R, hR, fun Z g hg ↦ ?_⟩
  obtain ⟨χ, hinj, -, hχ⟩ := H g hg
  obtain ⟨γ, rfl⟩ := hext χ hinj
  refine ⟨(gammaNaiveAction B N (.op (adjugateTranspose γ))).asIso.hom.app _
    ((gammaNaive B N).map g.op p), (naiveLevelEquiv Z).injective (Subtype.ext ?_)⟩
  simpa [adjugateTranspose_adjugateTranspose, MonoidHom.comp_assoc] using hχ.symm

/-- **Naive level problems as quotients of `[Γ(N)]`.** Let `N` be invertible on `B`, and let
`ψ : A →* (ℤ/Nℤ)²` be an embedding such that every other embedding is `ψ` followed by an invertible
matrix. If the problem of naive `A`-structures is relatively representable, then restriction along
`ψ` exhibits it as the quotient of `[Γ(N)]` by the subgroup `H` of `GL₂(ℤ/Nℤ)` of the matrices `g`
whose adjugate transpose `adj(g)ᵀ` fixes `ψ`. -/
theorem isFppfQuotient_naiveLevelMap (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (D : (naiveLevel B A).RelRepData) {H : Subgroup (GL (Fin 2) (ZMod N))}
    (hH : ∀ g, g ∈ H ↔
      (zmodProdMulAutEquiv N (adjugateTranspose g)).toMonoidHom.comp ψ = ψ)
    (hext : ∀ χ : A →* Multiplicative (ZMod N × ZMod N), Function.Injective χ →
      ∃ g : GL (Fin 2) (ZMod N), (zmodProdMulAutEquiv N g).toMonoidHom.comp ψ = χ) :
    IsFppfQuotient ((gammaNaiveAction B N).comp H.op.subtype) (naiveLevelMap B ψ hψ) := by
  rcases isEmpty_base_or_neZero hN with _ | _
  · exact .of_unique
  refine .of_relRepData D (fun g ↦ ?_) (fun X p p' h ↦ ?_) fun X q ↦
    exists_mem_fppfTopology_naiveLevelMap_app_eq hψ hN hext q
  · refine naiveLevel_hom_ext fun X α ↦ ?_
    simp [-MulEquiv.toMonoidHom_eq_coe, MonoidHom.comp_assoc, (hH _).mp g.property]
  · obtain ⟨R, hR, h⟩ := exists_mem_fppfTopology_map_gammaNaiveAction_app_eq hψ p p' h
    refine ⟨R, hR, fun Y f hf ↦ ?_⟩
    obtain ⟨g, hg, hgp⟩ := h f hf
    exact ⟨⟨.op g, (hH g).mpr hg⟩, hgp⟩

end NaiveLevelMap

/-! ### `[Γ(d)]` as a quotient of `[Γ(N)]` -/

/-- **`[Γ(d)]` is the quotient of `[Γ(N)]` by the matrices congruent to `1` modulo `d`**
(Katz–Mazur, 7.4.2), for `N = d * k` invertible on `B`, through `(P, Q) ↦ (kP, kQ)`. -/
theorem isFppfQuotient_gammaNaiveMul (hN : ∀ b : B, (N : B.residueField b) ≠ 0) {d k : ℕ}
    (h : d * k = N) (hk : k ≠ 0) :
    IsFppfQuotient ((gammaNaiveAction B N).comp (Matrix.GeneralLinearGroup.map (n := Fin 2)
      (ZMod.castHom (Dvd.intro k h) (ZMod d))).ker.op.subtype) (gammaNaiveMul B h hk) := by
  rcases isEmpty_base_or_neZero hN with _ | _
  · exact .of_unique
  have : NeZero d := ⟨left_ne_zero_of_mul (h ▸ NeZero.ne N)⟩
  have hmap : gammaNaiveMul B h hk = naiveLevelMap B _ (zmodProdMulCastHom_injective h hk) :=
    naiveLevel_hom_ext fun X α ↦ by simp
  rw [hmap]
  refine isFppfQuotient_naiveLevelMap _ hN gammaNaiveRelRepData (fun g ↦ ?_)
    fun χ ↦ exists_zmodProdMulAutEquiv_comp_zmodProdMulCastHom_eq h
  rw [zmodProdMulAutEquiv_comp_zmodProdMulCastHom_eq_iff h hk, MonoidHom.mem_ker,
    Matrix.GeneralLinearGroup.map_adjugateTranspose, map_eq_one_iff _
      (Function.LeftInverse.injective
        (adjugateTranspose_adjugateTranspose (Fintype.card_fin 2)))]

/-! ### `[Γ₁(N)]` as a quotient of `[Γ(N)]` -/

section GammaOne

/-- **`[Γ₁(N)]` is the quotient of `[Γ(N)]` by the matrices `!![1, b; 0, d]`** (Katz–Mazur, 7.4.2),
for naive structures and `N` invertible on `B`, through `(P, Q) ↦ Q`. -/
theorem isFppfQuotient_gammaNaiveToGammaOneNaive (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    IsFppfQuotient ((gammaNaiveAction B N).comp (GL2Gamma1 (ZMod N)).op.subtype)
      (gammaNaiveToGammaOneNaive B N) := by
  rcases isEmpty_base_or_neZero hN with _ | _
  · exact .of_unique
  have hinr : Function.Injective
      (AddMonoidHom.toMultiplicative (AddMonoidHom.inr (ZMod N) (ZMod N))) :=
    fun x y hxy ↦ by simpa using hxy
  have h : gammaNaiveToGammaOneNaive B N = naiveLevelMap B _ hinr :=
    naiveLevel_hom_ext fun X α ↦ by ext; simp
  rw [h]
  refine isFppfQuotient_naiveLevelMap hinr hN gammaOneNaiveRelRepData (fun g ↦ ?_)
    fun χ ↦ exists_zmodProdMulAutEquiv_comp_inr_eq
  -- both sides say that `adj(g)ᵀ` fixes the vector `(0, 1)`
  rw [GL2Gamma1.mem_iff]
  refine ⟨fun ⟨h₀₀, h₁₀⟩ ↦ MonoidHom.ext_mzmod ?_, fun h ↦ ?_⟩
  · simp [Matrix.adjugate_fin_two, h₀₀, h₁₀]
  · simpa [Matrix.adjugate_fin_two, and_comm] using DFunLike.congr_fun h (.ofAdd 1)

variable [NeZero N] (hN : ∀ b : B, (N : B.residueField b) ≠ 0)

/-- **`[Γ₁(N)]` is the quotient of `[Γ(N)]` by the matrices `!![1, b; 0, d]`** (Katz–Mazur, 7.4.2),
for Drinfeld `[Γ₁(N)]`-structures and `N` invertible on `B`, through `(P, Q) ↦ Q`. -/
theorem isFppfQuotient_gammaNaiveToGammaOne :
    IsFppfQuotient ((gammaNaiveAction B N).comp (GL2Gamma1 (ZMod N)).op.subtype)
      (gammaNaiveToGammaOne B N hN) := by
  rw [(IsIso.eq_comp_inv _).mpr (gammaNaiveToGammaOne_comp_gammaOneToGammaOneNaive (hN := hN))]
  exact (isFppfQuotient_gammaNaiveToGammaOneNaive hN).comp_of_isIso _

/-! ### `[Γ₁(N)]/H` and `[Γ₀(N)]` as quotients of `[Γ(N)]` -/

/-- **Quotients of `[Γ₁(N)]` as quotients of `[Γ(N)]`.** Let `N` be invertible on `B`, and let a
group `G` act on `[Γ₁(N)]` by diamond operators through `i : G →* (ℤ/Nℤ)ˣ`. If `ψ` exhibits `𝒬` as
the quotient of `[Γ₁(N)]` by `G`, then `(P, Q) ↦ ψ(Q)` exhibits `𝒬` as the quotient of `[Γ(N)]` by
the upper triangular matrices whose first diagonal entry lies in the image of `i`. -/
theorem IsFppfQuotient.gammaNaiveToGammaOne_comp {G : Type*} [Group G] {i : G →* (ZMod N)ˣ}
    {Q : ModuliProblem B} {ψ : gammaOne B N ⟶ Q}
    (h : IsFppfQuotient ((gammaOneDiamond B N).comp i) ψ) :
    IsFppfQuotient ((gammaNaiveAction B N).comp
        ((i.range.comap ((MonoidHom.fst _ _).comp GL2Borel.diag)).map
          (GL2Borel (ZMod N)).subtype).op.subtype)
      (gammaNaiveToGammaOne B N hN ≫ ψ) := by
  have hle : GL2Gamma1 (ZMod N) ≤ (i.range.comap ((MonoidHom.fst _ _).comp GL2Borel.diag)).map
      (GL2Borel (ZMod N)).subtype := fun g hg ↦ by
    have h : (GL2Borel.diag ⟨g, GL2Gamma1.le_GL2Borel hg⟩).1 = 1 :=
      Units.ext ((GL2Borel.diag_fst_val _).trans (GL2Gamma1.mem_iff.mp hg).1)
    exact ⟨⟨g, GL2Gamma1.le_GL2Borel hg⟩, ⟨1, by simp [h]⟩, rfl⟩
  refine IsFppfQuotient.trans (i := Subgroup.inclusion (Subgroup.op_le_op_iff.mpr hle)) ?_ h ?_
    fun a ↦ ?_
  · rw [MonoidHom.comp_assoc, Subgroup.subtype_comp_inclusion]
    exact isFppfQuotient_gammaNaiveToGammaOne hN
  · rintro ⟨g, x, ⟨a, ha⟩, hg⟩
    obtain rfl : g = .op x.val := MulOpposite.unop_injective hg.symm
    replace ha : i a = (GL2Borel.diag x).1 := ha
    exact ⟨a, by simp [ha]⟩
  · refine ⟨⟨.op (GL2Borel.mk (i a) 1 0), ⟨_, GL2Borel.mk_mem _ 1 0⟩, ⟨a, by simp⟩, rfl⟩, ?_⟩
    simpa using gammaNaiveAction_hom_comp_gammaNaiveToGammaOne (hN := hN)
      ⟨GL2Borel.mk (i a) 1 0, GL2Borel.mk_mem _ 1 0⟩

/-- **`[Γ₁(N)]/H` is the quotient of `[Γ(N)]` by the upper triangular matrices whose first diagonal
entry lies in `H`**, for `N` invertible on `B` and a subgroup `H` of `(ℤ/Nℤ)ˣ`. -/
theorem isFppfQuotient_comp_gammaOneQuotientπ (H : Subgroup (ZMod N)ˣ) :
    IsFppfQuotient ((gammaNaiveAction B N).comp
        ((H.comap ((MonoidHom.fst _ _).comp GL2Borel.diag)).map
          (GL2Borel (ZMod N)).subtype).op.subtype)
      (gammaNaiveToGammaOne B N hN ≫ gammaOneQuotientπ hN H) := by
  have h := IsFppfQuotient.gammaNaiveToGammaOne_comp hN
    (isFppfQuotient_freeQuotientπ (hasProperty_isAffineHom_gammaOneRelRepData B N)
      ((actsFreely_gammaOneDiamond hN).comp H.subtype_injective))
  rwa [H.range_subtype] at h

/-- **`[Γ₀(N)]` is the quotient of `[Γ(N)]` by the upper triangular matrices** (Katz–Mazur, 7.4.2),
for `N` invertible on `B`, through `(P, Q) ↦ ⟨Q⟩`. -/
theorem isFppfQuotient_comp_gammaOneToGammaZero :
    IsFppfQuotient ((gammaNaiveAction B N).comp (GL2Borel (ZMod N)).op.subtype)
      (gammaNaiveToGammaOne B N hN ≫ gammaOneToGammaZero B N) := by
  have h := IsFppfQuotient.gammaNaiveToGammaOne_comp hN (i := .id _)
    (isFppfQuotient_gammaOneToGammaZero B N hN)
  rwa [MonoidHom.range_eq_top.mpr Function.surjective_id, Subgroup.comap_top,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h

end GammaOne

/-! ### Comparison with the quotient by the free action -/

section Comparison

variable [NeZero N] {H : Subgroup (GL (Fin 2) (ZMod N))} {Q : ModuliProblem B}
  {ψ : gammaNaive B N ⟶ Q}

/-- **Uniqueness of the quotient of `[Γ(N)]` by `H`.** Where `N` is invertible, if `ψ` exhibits `𝒬`
as the fppf quotient of `[Γ(N)]` by `H`, then `𝒬` is isomorphic to the moduli problem `[Γ(N)]/H`
constructed from the free action of `H`, by the isomorphism compatible with the projections
(`gammaNaiveQuotientπ_comp_gammaNaiveQuotientIso_hom`). -/
noncomputable def IsFppfQuotient.gammaNaiveQuotientIso
    (h : IsFppfQuotient ((gammaNaiveAction B N).comp H.op.subtype) ψ)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) : gammaNaiveQuotient B H ≅ Q :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_isFinite_gammaNaiveRelRepData hN)
  (gammaNaiveKatzMazurQuotientData H).iso (h.katzMazurQuotientData gammaNaiveRelRepData) (by simp)

/-- The projection to `[Γ(N)]/H` followed by the comparison isomorphism is the given quotient
morphism `ψ`. -/
@[reassoc (attr := simp)]
theorem IsFppfQuotient.gammaNaiveQuotientπ_comp_gammaNaiveQuotientIso_hom
    (h : IsFppfQuotient ((gammaNaiveAction B N).comp H.op.subtype) ψ)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gammaNaiveQuotientπ B H ≫ (h.gammaNaiveQuotientIso hN).hom = ψ := by
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_isFinite_gammaNaiveRelRepData hN)
  simpa [gammaNaiveQuotientIso] using (gammaNaiveKatzMazurQuotientData H).q_comp_iso_hom
    (h.katzMazurQuotientData gammaNaiveRelRepData) (by simp)

/-- The given quotient morphism `ψ` followed by the inverse of the comparison isomorphism is the
projection to `[Γ(N)]/H`. -/
@[reassoc (attr := simp)]
theorem IsFppfQuotient.comp_gammaNaiveQuotientIso_inv
    (h : IsFppfQuotient ((gammaNaiveAction B N).comp H.op.subtype) ψ)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    ψ ≫ (h.gammaNaiveQuotientIso hN).inv = gammaNaiveQuotientπ B H := by
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_isFinite_gammaNaiveRelRepData hN)
  simpa [gammaNaiveQuotientIso] using (gammaNaiveKatzMazurQuotientData H).q_comp_iso_inv
    (h.katzMazurQuotientData gammaNaiveRelRepData) (by simp)

end Comparison

end TauCeti.AlgebraicGeometry.ModuliProblem
