/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.SkewMonoidAlgebra.Action
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Module.LinearMap.Semilinear.Average

/-!
# Maschke's theorem for skew group algebras

Let a finite group `G` act on a commutative semisimple ring `R` by ring automorphisms, for example
on a field, and suppose that the order of `G` is invertible in `R`. The skew group algebra
`R{G} = SkewMonoidAlgebra R G`, with `single g a * single h b = single (g * h) (a * g • b)`, is
semisimple. Its modules are the semilinear representations of `G` over `R`, so each semilinear
representation is completely reducible.

It follows that each irreducible semilinear representation is a direct summand of the regular
representation `R{G}`. The action of `G` on `R` can be nontrivial, so this is not a case of
Mathlib's theorem for `MonoidAlgebra`.

## Main results

* `SkewMonoidAlgebra.isSemisimpleModule_of_isUnit_natCard`: each module over `R{G}` is semisimple.
* `SkewMonoidAlgebra.instIsSemisimpleRing`: `F{G}` is a semisimple ring for a field `F` in which the
  order of `G` is not zero.
* `SkewMonoidAlgebra.exists_leftInverse_of_isSimpleModule`: a simple module over `R{G}` is a direct
  summand of `R{G}`.
* `SkewMonoidAlgebra.exists_equivariant_leftInverse`: the same for a semilinear representation
  without proper invariant submodules, by equivariant linear maps.

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview* (2005),
  Lemma 4.2.3 and Corollary 4.2.9.
-/

public section

namespace SkewMonoidAlgebra

variable {R G : Type*} [CommRing R] [IsSemisimpleRing R] [Group G] [Finite G]
  [MulSemiringAction G R]

/-- **Maschke's theorem for skew group algebras.** Let a finite group `G` act on a commutative
semisimple ring `R`, and let the order of `G` be invertible in `R`. Then each module over
`SkewMonoidAlgebra R G` is semisimple. -/
theorem isSemisimpleModule_of_isUnit_natCard (hG : IsUnit (Nat.card G : R)) (M : Type*)
    [AddCommGroup M] [Module (SkewMonoidAlgebra R G) M] :
    IsSemisimpleModule (SkewMonoidAlgebra R G) M := by
  have := Fintype.ofFinite G
  let : Invertible (Fintype.card G : R) := (Nat.card_eq_fintype_card (α := G) ▸ hG).invertible
  -- `M` is a semilinear representation: `r` acts as `single 1 r`, and `g` as `single g 1`.
  let : Module R M := .compHom M (singleOneRingHom : R →+* SkewMonoidAlgebra R G)
  let : DistribMulAction G M := .compHom M (of R G)
  have hR (r : R) (x : M) : r • x = (single 1 r : SkewMonoidAlgebra R G) • x := rfl
  have hg (g : G) (x : M) : g • x = (single g 1 : SkewMonoidAlgebra R G) • x := rfl
  have : SMulDistribClass G R M := ⟨fun g r x ↦ by
    simp only [hR, hg, ← mul_smul, single_mul_single, one_mul, mul_one, smul_one]⟩
  refine { toComplementedLattice := ⟨fun N ↦ ?_⟩ }
  let W : Submodule R M := { N.toAddSubmonoid with smul_mem' := fun r _ hx ↦ N.smul_mem _ hx }
  obtain ⟨W₀, h₀⟩ := exists_isCompl W
  obtain ⟨W', hW', hGW'⟩ :=
    Submodule.exists_isCompl_forall_smul_mem h₀ fun g w hw ↦ N.smul_mem (single g 1) hw
  let N' : Submodule (SkewMonoidAlgebra R G) M :=
    { W'.toAddSubmonoid with
      smul_mem' := fun a x hx ↦ by
        induction a using induction_on with
        | zero => simp
        | single g r =>
          have h : (single g r : SkewMonoidAlgebra R G) • x = r • g • x := by
            simp only [hR, hg, ← mul_smul, single_mul_single, one_mul, one_smul, mul_one]
          exact h ▸ W'.smul_mem r (hGW' g x hx)
        | add a b ha hb => exact add_smul a b x ▸ W'.add_mem ha hb }
  -- `N'` and `W'` have the same elements, and so do `N` and `W`.
  have hdisj := Submodule.disjoint_def.1 hW'.disjoint
  have hcodisj := Submodule.codisjoint_iff_exists_add_eq.1 hW'.codisjoint
  exact ⟨N', Submodule.disjoint_def.2 hdisj, Submodule.codisjoint_iff_exists_add_eq.2 hcodisj⟩

/-- **Maschke's theorem for skew group algebras over a field.** If the order of the finite group `G`
is not zero in the field `F`, the skew group algebra of `G` over `F` is a semisimple ring. -/
instance instIsSemisimpleRing {F : Type*} [Field F] [MulSemiringAction G F]
    [NeZero (Nat.card G : F)] : IsSemisimpleRing (SkewMonoidAlgebra F G) :=
  isSemisimpleModule_of_isUnit_natCard (NeZero.ne _).isUnit _

/-- A simple module over a skew group algebra is a direct summand of the regular module, if the
order of the group is invertible. -/
theorem exists_leftInverse_of_isSimpleModule (hG : IsUnit (Nat.card G : R)) (M : Type*)
    [AddCommGroup M] [Module (SkewMonoidAlgebra R G) M] [IsSimpleModule (SkewMonoidAlgebra R G) M] :
    ∃ (i : M →ₗ[SkewMonoidAlgebra R G] SkewMonoidAlgebra R G)
      (p : SkewMonoidAlgebra R G →ₗ[SkewMonoidAlgebra R G] M), p ∘ₗ i = .id := by
  have : IsSemisimpleRing (SkewMonoidAlgebra R G) := isSemisimpleModule_of_isUnit_natCard hG _
  have := Module.projective_of_isSemisimpleRing (SkewMonoidAlgebra R G) M
  have := IsSimpleModule.nontrivial (SkewMonoidAlgebra R G) M
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨i, hi⟩ := Module.projective_lifting_property
    (LinearMap.toSpanSingleton (SkewMonoidAlgebra R G) M x) .id
    (IsSimpleModule.toSpanSingleton_surjective _ hx)
  exact ⟨i, _, hi⟩

/-- **Irreducible semilinear representations are direct summands of the regular representation.**
Let `M` be a semilinear representation of `G` over `R` that is not zero and has no invariant
submodule other than `⊥` and `⊤`. If the order of `G` is invertible in `R`, there are equivariant
`R`-linear maps `i : M → R{G}` and `p : R{G} → M` with `p ∘ i = id`. Here `g : G` acts on `R{G}` by
multiplication by `single g 1` from the left. -/
theorem exists_equivariant_leftInverse (hG : IsUnit (Nat.card G : R)) {M : Type*}
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulDistribClass G R M] [Nontrivial M]
    (hM : ∀ W : Submodule R M, (∀ (g : G), ∀ x ∈ W, g • x ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ (i : M →ₗ[R] SkewMonoidAlgebra R G) (p : SkewMonoidAlgebra R G →ₗ[R] M), p ∘ₗ i = .id ∧
      (∀ (g : G) (x : M), i (g • x) = single g 1 * i x) ∧
      ∀ (g : G) (y : SkewMonoidAlgebra R G), p (single g 1 * y) = g • p y := by
  let : Module (SkewMonoidAlgebra R G) M := .compHom M (toAddMonoidEnd (k := R) (G := G) M)
  have hs (g : G) (r : R) (x : M) : (single g r : SkewMonoidAlgebra R G) • x = r • g • x :=
    toAddMonoidEnd_single g r x
  have hs1 (r : R) (x : M) : (single 1 r : SkewMonoidAlgebra R G) • x = r • x := by
    rw [hs, one_smul]
  have hsg (g : G) (x : M) : (single g 1 : SkewMonoidAlgebra R G) • x = g • x := by
    rw [hs, one_smul]
  have hmul (r : R) (y : SkewMonoidAlgebra R G) : single 1 r * y = r • y := by
    induction y using induction_on with
    | zero => simp
    | single g a => simp [single_mul_single, smul_single]
    | add a b ha hb => rw [mul_add, ha, hb, smul_add]
  have : IsSimpleModule (SkewMonoidAlgebra R G) M := by
    refine { toIsSimpleOrder := { eq_bot_or_eq_top := fun N ↦ ?_ } }
    refine (hM { N.toAddSubmonoid with smul_mem' := fun r x hx ↦ hs1 r x ▸ N.smul_mem _ hx }
      fun g x hx ↦ hsg g x ▸ N.smul_mem _ hx).imp (fun h ↦ ?_) fun h ↦ ?_
    · exact SetLike.ext fun x ↦ SetLike.ext_iff.1 h x
    · exact SetLike.ext fun x ↦ SetLike.ext_iff.1 h x
  obtain ⟨i, p, hip⟩ := exists_leftInverse_of_isSimpleModule hG M
  refine ⟨{ i with map_smul' := fun r x ↦ ?_ }, { p with map_smul' := fun r y ↦ ?_ },
    LinearMap.ext fun x ↦ LinearMap.congr_fun hip x, fun g x ↦ ?_, fun g y ↦ ?_⟩
  · exact (congrArg i (hs1 r x).symm).trans ((i.map_smul _ x).trans (hmul r _))
  · exact (congrArg p (hmul r y).symm).trans ((p.map_smul (single 1 r) y).trans (hs1 r _))
  · exact (congrArg i (hsg g x).symm).trans (i.map_smul _ x)
  · exact (p.map_smul (single g 1) y).trans (hsg g _)

end SkewMonoidAlgebra
