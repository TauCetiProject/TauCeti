/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Janko.Two.Basic
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Chain
import TauCeti.GroupTheory.GroupAction.Orbit.Closure
import TauCeti.GroupTheory.Perm.InvariantRelation.BitMask.Rigidity
import TauCeti.GroupTheory.Perm.InvariantRelation.BitMask.Table

/-!
# Basic orbits and a base of the second Janko group

The degree-100 ATLAS model `TauCeti.Sporadic.J2` has basic-orbit lengths `100, 63, 24, 4` along
the base `0, 1, 2, 3`, and its four-point stabilizer is trivial (`stabilizerChain_four_eq_bot`).
Together these reduce `Nat.card J2` along the stabilizer chain and determine the orders of its
three-point stabilizer (`4`) and two-point stabilizer (`96`).

The lower bounds come from short words in the two ATLAS generators: two elements fixing `0`, two
elements fixing `0` and `1`, and an element of order four generating the three-point stabilizer. The
first two elements move every point of the second orbit step by step to `1`, and together with `a`
they do so for all the points, which gives the first orbit. The next two move every point of the
third orbit to `2`. Two tables of the lengths of these paths prove this
(`MulAction.subset_orbit_subgroup_of_forall_exists_lt`).

For the upper bounds and base rigidity, a binary relation on the 100 points, kept as the bit masks
`row`, is checked to be invariant under both generators. Its row at `0` bounds the second orbit
(`63`), and the points other than `1` in that row and outside the row at `1` bound the third orbit
(`24`). An element fixing some points also preserves the parities of the numbers of related points
in the sets that the rows of these points cut out (`TauCeti.bitRowCell`). Hence every permutation
that preserves the relation and fixes `0, 1, 2, 3` fixes ten points whose rows tell all the points
apart, so it is trivial. In the same way the image of `3` under the three-point stabilizer is one of
eight points; the four candidates outside `{3, 6, 41, 56}` are excluded by composing with an
explicit odd involution that preserves the relation and fixes `0, 1, 2`, since every element of `J2`
is an even permutation (`le_alternatingGroup`). All finite tables are private proof data checked in
the Lean kernel.

The upper bounds from an invariant relation kept as bit masks, and the rigidity from the numbers of
related points in the sets that its rows cut out, follow the same method as
`TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.One.Orbits`.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, representation `J2G1-p100B0`, <https://brauer.maths.qmul.ac.uk/Atlas/v3/>.
* Á. Seress, *Permutation Group Algorithms*, Cambridge Tracts in Mathematics 152,
  Cambridge University Press, 2003, §4.1 (basic orbits and the order formula).
-/

public section

namespace TauCeti.Sporadic.J2

open MulAction

/-- The ordered points `0, 1, 2, …`, reduced modulo 100, used for the stabilizer chain. -/
def basePoint (i : ℕ) : Fin 100 := Fin.ofNat 100 i

/-- The stabilizer-chain base is the natural-number sequence reduced modulo 100. -/
theorem basePoint_def (i : ℕ) : basePoint i = Fin.ofNat 100 i := (rfl)

/-! ### Elements fixing the first points -/

/-- The first of two elements of `J₂` that fix `0`. -/
private def s₀ : Equiv.Perm (Fin 100) := a * b * a

/-- The second of two elements of `J₂` that fix `0`. -/
private def t₀ : Equiv.Perm (Fin 100) := (b * a * b⁻¹ * a) ^ 2 * b

/-- The first of two elements of `J₂` that fix `0` and `1`. -/
private def s₁ : Equiv.Perm (Fin 100) := t₀⁻¹ * (s₀ * t₀) ^ 2

/-- The second of two elements of `J₂` that fix `0` and `1`. -/
private def t₁ : Equiv.Perm (Fin 100) := (s₀ * t₀) ^ 2 * t₀

/-- An element of `J₂` that fixes `0, 1, 2` and cycles `(3 56 41 6)`. -/
private def tailCycle : Equiv.Perm (Fin 100) := s₁ * t₁ * s₁⁻¹

private theorem s₀_mem : s₀ ∈ J2.stabilizerChain basePoint 1 :=
  (Subgroup.mem_stabilizerChain_iff J2 basePoint).mpr
    ⟨mul_mem (mul_mem a_mem b_mem) a_mem, by decide +kernel⟩

private theorem t₀_mem : t₀ ∈ J2.stabilizerChain basePoint 1 :=
  (Subgroup.mem_stabilizerChain_iff J2 basePoint).mpr
    ⟨mul_mem (pow_mem (mul_mem (mul_mem (mul_mem b_mem a_mem) (inv_mem b_mem)) a_mem) 2) b_mem,
      by decide +kernel⟩

private theorem s₁_mem : s₁ ∈ J2.stabilizerChain basePoint 2 := by
  have h : s₁ ∈ J2.stabilizerChain basePoint 1 :=
    mul_mem (inv_mem t₀_mem) (pow_mem (mul_mem s₀_mem t₀_mem) 2)
  exact (Subgroup.mem_stabilizerChain_iff J2 basePoint).mpr
    ⟨J2.stabilizerChain_le basePoint 1 h, by decide +kernel⟩

private theorem t₁_mem : t₁ ∈ J2.stabilizerChain basePoint 2 := by
  have h : t₁ ∈ J2.stabilizerChain basePoint 1 :=
    mul_mem (pow_mem (mul_mem s₀_mem t₀_mem) 2) t₀_mem
  exact (Subgroup.mem_stabilizerChain_iff J2 basePoint).mpr
    ⟨J2.stabilizerChain_le basePoint 1 h, by decide +kernel⟩

private theorem tailCycle_mem : tailCycle ∈ J2.stabilizerChain basePoint 3 := by
  have h : tailCycle ∈ J2.stabilizerChain basePoint 2 :=
    mul_mem (mul_mem s₁_mem t₁_mem) (inv_mem s₁_mem)
  exact (Subgroup.mem_stabilizerChain_iff J2 basePoint).mpr
    ⟨J2.stabilizerChain_le basePoint 2 h, by decide +kernel⟩

/-! ### Transitivity -/

/- Digit `x` in base `16` is the length of a path from `x` to `1` on which each step is `s₀`, `t₀`
or `a`. For the points of the orbit of `1` under the stabilizer of `0`, the steps are `s₀` and `t₀`
only. -/
private def depth (x : Fin 100) : ℕ :=
  Nat.readField 4 (Nat.ofDigits (2 ^ 200)
    [0x56442574773543675354256521465486473527566376458407,
     0x41545366456467566563656555764554635367655674566755]) x

private theorem depth_lt : ∀ x : Fin 100, x ≠ 1 →
    depth (s₀ x) < depth x ∨ depth (t₀ x) < depth x ∨ depth (a x) < depth x := by
  decide +kernel

/-- The ATLAS model of `J₂` is transitive on its 100 points. -/
instance : IsPretransitive J2 (Fin 100) := by
  refine (isPretransitive_iff_base (1 : Fin 100)).mpr fun x ↦ mem_orbit_iff.mp <|
    subset_orbit_subgroup_of_forall_exists_lt (T := Set.univ) depth (fun x _ hx ↦ ?_)
      (Set.mem_univ x)
  obtain h | h | h := depth_lt x hx
  exacts [⟨s₀, J2.stabilizerChain_le basePoint 1 s₀_mem, Set.mem_univ _, h⟩,
    ⟨t₀, J2.stabilizerChain_le basePoint 1 t₀_mem, Set.mem_univ _, h⟩,
    ⟨a, a_mem, Set.mem_univ _, h⟩]

/-- The first basic orbit of the ATLAS model has length 100. -/
@[simp]
theorem ncard_orbit_zero :
    (orbit (J2.stabilizerChain basePoint 0) (basePoint 0)).ncard = 100 := by
  rw [Subgroup.stabilizerChain_zero]
  simp [orbit_eq_univ]

/-! ### A binary invariant bounding the second basic orbit -/

/- Bit `y` of row `x` tells whether the points `x` and `y` are related. The rows are the orbit of
`(0, 1)` under the diagonal action, computed offline; only invariance is used below. -/
private def row (x : ℕ) : ℕ :=
  #[
    1260037084950420209101682963278,
    1068146914953952371105856976689,
    791892227028897935575255529217,
    1040801554097145944935304445921,
    1244105441798120578055059339202,
    1027386201076980004502142301386,
    1167713484056605635003691725497,
    277294334290856753847468783224,
    1168611745824205410015481845279,
    81662206463580130178437196255,
    1253799750817326654823217471934,
    860328103918828141538277503496,
    1057939909906360306818288151039,
    672028619370908592426953006847,
    233229359737248799480427033043,
    1063968331728434491856461327933,
    1231236545393637860772851406498,
    510569701303584401184138289103,
    591393212581966541933326810706,
    470373260409301427632425401789,
    950372632167574453674469694430,
    1247825942982670906908626181194,
    775866278916615881887385044723,
    632005176911851705505598943097,
    228631476556608959815418904191,
    717380018039402287405230628211,
    1262595451691832861279361935582,
    939803139529876879987505310591,
    801327366101800057539462680183,
    524223451064230250519430260335,
    1181839807549734677387450546869,
    1146909019377066209382836640185,
    890278808973703891708068888481,
    1216570870290073954868123298734,
    525021918987760129955046550735,
    1224775907194931075427819276989,
    1066078161715882411603865103210,
    1241590785966028247589114347381,
    945637888797351551618373214494,
    1079423947141109594901092185285,
    231768853997450730363575130031,
    631656313249694551329368522697,
    442869237899261330749474863863,
    1147431034220052996384693805923,
    504767893923382687946706648540,
    582397441486698432555444643167,
    882302146767956503197987247742,
    140871208074192494210992594859,
    1006907694349552980553318080222,
    1244965575902865604760573836817,
    1246874189525778870891150893038,
    308810932033022823976694953956,
    1103391239806769802113407413786,
    840386332397080985351705421740,
    311805946803058548873801989984,
    1228652991704779715626430167486,
    1059346272030521435063674071001,
    442248908904490831716951208747,
    804948437281689015842282089719,
    697616960804390753304973332952,
    586772195872056203213641972070,
    697551328838473455100182364028,
    554446095968203877777835007679,
    1236711308069918803372979257309,
    455383446984781500983478310973,
    1267021418639427727014543729338,
    618898611467427841817846901999,
    1059555624465148365539557531335,
    1246423959833504959481193683822,
    909885394147725001404236419181,
    1252098504645803145750302809083,
    342118443774153103160666224412,
    878818907183713624056377372815,
    375813584050980150453306075571,
    1100213749659393630400559268573,
    851388298810088285481174822283,
    788562250813860177065805319657,
    305529251435017105360861109239,
    984403800239429959825076246526,
    254424993358929005881396678012,
    544518322945954965600492761716,
    39582632267527614252207135771,
    1028694178241237718133557923783,
    593670968199754742007092400054,
    1024744459435173928185819295686,
    1202532098783266915343715939765,
    863172273561259180180033616787,
    362453326899780150193291185076,
    286881959880028469972741844987,
    1120838342872099789771217125311,
    1144934709320770173949078963173,
    406430483152755845151858473414,
    784099292815807666659221994998,
    128280168031531107574030983679,
    1234341619313968570942957223079,
    1065195714403348372366021971317,
    235567306608553286967811217055,
    1052067285865806167028069256657,
    222439058726157377623894758779,
    224826793968475054683932704127].getD x 0

private theorem testBit_row_apply_apply {g : Equiv.Perm (Fin 100)} (hg : g ∈ J2) (x y : Fin 100) :
    (row (g x)).testBit (g y) = (row x).testBit y := by
  rw [J2_def] at hg
  refine testBit_bitRow_apply_apply_of_mem_closure ?_ hg x y
  rintro _ (rfl | rfl)
  exacts [testBit_bitRow_apply_apply_of_table (by decide +kernel),
    testBit_bitRow_apply_apply_of_table (by decide +kernel)]

private def secondOrbit : Finset (Fin 100) :=
  {1, 2, 3, 6, 8, 9, 12, 13, 14, 15, 17, 19, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34,
    35, 37, 39, 40, 41, 42, 43, 45, 47, 49, 56, 57, 58, 62, 63, 64, 66, 67, 69, 70, 72, 73,
    74, 75, 76, 77, 81, 82, 85, 86, 88, 89, 90, 93, 94, 95, 96, 97, 98, 99}

private theorem mem_secondOrbit (x : Fin 100) :
    x ∈ secondOrbit ↔ (row 0).testBit x = true := by
  revert x
  decide +kernel

private theorem secondOrbit_descent : ∀ x ∈ secondOrbit, x ≠ 1 →
    s₀ x ∈ secondOrbit ∧ depth (s₀ x) < depth x ∨
      t₀ x ∈ secondOrbit ∧ depth (t₀ x) < depth x := by
  decide +kernel

private theorem orbit_stabilizer_eq_secondOrbit :
    orbit (J2.stabilizerChain basePoint 1) (basePoint 1) = secondOrbit := by
  have h0 : basePoint 0 = 0 := by decide +kernel
  have h1 : basePoint 1 = 1 := by decide +kernel
  rw [h1]
  refine Set.Subset.antisymm ?_ <|
    subset_orbit_subgroup_of_forall_exists_lt depth fun x hx hx1 ↦
      (secondOrbit_descent x hx hx1).elim (⟨s₀, s₀_mem, ·⟩) (⟨t₀, t₀_mem, ·⟩)
  rw [Subgroup.stabilizerChain_succ, Subgroup.stabilizerChain_zero, h0]
  rintro _ ⟨g, rfl⟩
  apply (mem_secondOrbit _).2
  have hfix : (g : Equiv.Perm (Fin 100)) 0 = 0 := by
    simpa only [Equiv.Perm.smul_def] using mem_stabilizer_iff.mp g.property.2
  exact (testBit_bitRow_apply_of_apply_eq (testBit_row_apply_apply g.property.1) hfix 1).trans
    (by decide +kernel)

/-- The orbit of `1` under the point stabilizer of `0` in the ATLAS model of `J₂`.
It has only 63 points rather than all 99 points different from `0`. -/
theorem orbit_stabilizer_zero_one :
    orbit (J2.stabilizerChain basePoint 1) (basePoint 1) =
      ({1, 2, 3, 6, 8, 9, 12, 13, 14, 15, 17, 19, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34,
        35, 37, 39, 40, 41, 42, 43, 45, 47, 49, 56, 57, 58, 62, 63, 64, 66, 67, 69, 70, 72, 73,
        74, 75, 76, 77, 81, 82, 85, 86, 88, 89, 90, 93, 94, 95, 96, 97, 98, 99} :
        Finset (Fin 100)) := by
  simpa only [secondOrbit] using orbit_stabilizer_eq_secondOrbit

/-- The second basic orbit, for the ordered base beginning `0, 1`, has length 63. -/
@[simp]
theorem ncard_orbit_stabilizer_zero_one :
    (orbit (J2.stabilizerChain basePoint 1) (basePoint 1)).ncard = 63 := by
  rw [orbit_stabilizer_eq_secondOrbit, Set.ncard_coe_finset]
  decide +kernel

/-- The first two basic orbits reduce the order of `J₂` to that of its two-point stabilizer.
No order for the remaining stabilizer is assumed. -/
theorem card_eq_mul_card_stabilizer_zero_one :
    Nat.card J2 = 6300 * Nat.card (J2.stabilizerChain basePoint 2) := by
  simpa only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    ncard_orbit_zero, ncard_orbit_stabilizer_zero_one, Nat.reduceMul] using
    (J2.prod_ncard_orbit_mul_card_stabilizerChain basePoint 2).symm

/-! ### The third basic orbit -/

private def thirdOrbit : Finset (Fin 100) :=
  {2, 3, 6, 15, 19, 23, 30, 31, 32, 35, 37, 39, 41, 49, 56, 63, 64, 69, 74, 76, 85, 90, 95, 97}

private theorem mem_thirdOrbit : ∀ x : Fin 100,
    x ∈ thirdOrbit ↔ x ≠ 1 ∧ (row 0).testBit x = true ∧ (row 1).testBit x = false := by
  decide +kernel

/- Digit `x` in base `16` is the length of a path from `x` to `2` with the steps `s₁` and `t₁`, for
the points of the third orbit. -/
private def thirdDepth (x : Fin 100) : ℕ :=
  Nat.readField 4 (Nat.ofDigits (2 ^ 200)
    [0x50000000304020100416000000400040006000000005002000,
     0x00405000050000200000000403000050000330000003000000]) x

private theorem thirdOrbit_descent : ∀ x ∈ thirdOrbit, x ≠ 2 →
    s₁ x ∈ thirdOrbit ∧ thirdDepth (s₁ x) < thirdDepth x ∨
      t₁ x ∈ thirdOrbit ∧ thirdDepth (t₁ x) < thirdDepth x := by
  decide +kernel

/-- The third basic orbit of the ATLAS model of `J₂`: the points reachable from `2` while
fixing `0` and `1`. -/
theorem orbit_stabilizer_zero_one_two :
    orbit (J2.stabilizerChain basePoint 2) (basePoint 2) =
      ({2, 3, 6, 15, 19, 23, 30, 31, 32, 35, 37, 39, 41, 49, 56, 63, 64, 69, 74, 76, 85, 90, 95,
        97} : Finset (Fin 100)) := by
  -- Fold the literal finset to match the membership lemma and the descent for the private data.
  change orbit (J2.stabilizerChain basePoint 2) (basePoint 2) = thirdOrbit
  have h0 : basePoint 0 = 0 := by decide +kernel
  have h1 : basePoint 1 = 1 := by decide +kernel
  have h2 : basePoint 2 = 2 := by decide +kernel
  rw [h2]
  refine Set.Subset.antisymm ?_ <|
    subset_orbit_subgroup_of_forall_exists_lt thirdDepth fun x hx hx2 ↦
      (thirdOrbit_descent x hx hx2).elim (⟨s₁, s₁_mem, ·⟩) (⟨t₁, t₁_mem, ·⟩)
  rintro _ ⟨g, rfl⟩
  obtain ⟨hg, hfix⟩ := (Subgroup.mem_stabilizerChain_iff _ _).mp g.property
  have hg0 : (g : Equiv.Perm (Fin 100)) 0 = 0 := by
    simpa only [h0, Equiv.Perm.smul_def] using hfix 0 (by decide)
  have hg1 : (g : Equiv.Perm (Fin 100)) 1 = 1 := by
    simpa only [h1, Equiv.Perm.smul_def] using hfix 1 (by decide)
  apply (mem_thirdOrbit _).mpr
  refine ⟨?_, ?_, ?_⟩
  · exact fun he ↦ (by decide : (2 : Fin 100) ≠ 1) (g.val.injective (he.trans hg1.symm))
  · exact (testBit_bitRow_apply_of_apply_eq (testBit_row_apply_apply hg) hg0 2).trans
      (by decide +kernel)
  · exact (testBit_bitRow_apply_of_apply_eq (testBit_row_apply_apply hg) hg1 2).trans
      (by decide +kernel)

/-- The third basic orbit, for the ordered base beginning `0, 1, 2`, has length 24. -/
@[simp]
theorem ncard_orbit_stabilizer_zero_one_two :
    (orbit (J2.stabilizerChain basePoint 2) (basePoint 2)).ncard = 24 := by
  rw [orbit_stabilizer_zero_one_two, Set.ncard_coe_finset]
  decide +kernel

/-- The first three basic orbits reduce the order of `J₂` to `151200` times the order of its
three-point stabilizer. No order or triviality of that stabilizer is assumed. -/
theorem card_eq_mul_card_stabilizer_zero_one_two :
    Nat.card J2 = 151200 * Nat.card (J2.stabilizerChain basePoint 3) := by
  simpa only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    ncard_orbit_zero, ncard_orbit_stabilizer_zero_one, ncard_orbit_stabilizer_zero_one_two,
    Nat.reduceMul] using
    (J2.prod_ncard_orbit_mul_card_stabilizerChain basePoint 3).symm

/-! ### Four-point base rigidity -/

/- Points whose rows tell all the points apart. Each of them is told apart from all the other points
by its relation to `0, 1, 2, 3` and the parities of its numbers of related points in the sets that
these relations cut out, so a permutation that preserves the relation and fixes `0, 1, 2, 3` fixes
it. -/
private def fixedPts : List (Fin 100) := [0, 1, 2, 11, 15, 32, 57, 70, 77, 88]

private theorem eq_one_of_fix_four (g : Equiv.Perm (Fin 100))
    (hg : ∀ x y : Fin 100, (row (g x)).testBit (g y) = (row x).testBit y)
    (hfix : ∀ x : Fin 100, x.val < 4 → g x = x) : g = 1 :=
  eq_one_of_bitRowCell_of_bitPlanesCell (row := row) (k := 1) (B := [0, 1, 2, 3]) (F := fixedPts)
    hg (by simp [hfix]) (by decide +kernel) (by decide +kernel)

private theorem basePoint_coe (x : Fin 100) : basePoint x.val = x := by
  rw [basePoint_def, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]

private theorem apply_eq_self_of_mem_stabilizerChain {g : Equiv.Perm (Fin 100)} {n : ℕ}
    (hg : g ∈ J2.stabilizerChain basePoint n) {x : Fin 100} (hx : x.val < n) : g x = x := by
  obtain ⟨_, hfix⟩ := (Subgroup.mem_stabilizerChain_iff J2 basePoint).mp hg
  simpa only [basePoint_coe, Equiv.Perm.smul_def] using hfix x.val hx

/-- The points `0, 1, 2, 3` form a base of the ATLAS model of `J₂`. -/
theorem stabilizerChain_four_eq_bot : J2.stabilizerChain basePoint 4 = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  exact eq_one_of_fix_four g
    (testBit_row_apply_apply ((Subgroup.mem_stabilizerChain_iff J2 basePoint).mp hg).1)
    fun _ ↦ apply_eq_self_of_mem_stabilizerChain hg

/-! ### The fourth basic orbit -/

/- The points with the relations of `3` to `0, 1, 2` and the same parities of the numbers of related
points in the sets that these relations cut out. -/
private theorem testBit_bitRowCell_three : ∀ x : Fin 100,
    (bitRowCell row 1 ([0, 1, 2] : List (Fin 100)) 3).testBit x = true →
      x ∈ ({3, 6, 41, 56} : Finset (Fin 100)) ∨ x ∈ ({23, 31, 49, 97} : Finset (Fin 100)) := by
  decide +kernel

-- An outer involutive automorphism of the relation fixing `0, 1, 2` and exchanging `43` pairs.
-- Being an odd permutation, it cannot belong to `J2`.
private def oddSymmetry : Equiv.Perm (Fin 100) :=
  let f (i : Fin 100) : Fin 100 := (#[
    #[0, 1, 2, 23, 21, 5, 31, 54, 34, 72, 10, 59, 42, 40, 86, 37, 16, 82, 52, 95],
    #[38, 4, 88, 3, 58, 47, 91, 77, 99, 29, 90, 6, 76, 55, 8, 64, 65, 15, 20, 63],
    #[13, 49, 12, 73, 71, 67, 92, 25, 84, 41, 83, 79, 18, 61, 7, 33, 97, 70, 24, 11],
    #[68, 53, 89, 39, 35, 36, 94, 45, 60, 69, 57, 44, 9, 43, 74, 81, 32, 27, 78, 51],
    #[87, 75, 17, 50, 48, 85, 14, 80, 22, 62, 30, 26, 46, 93, 66, 19, 96, 56, 98, 28]] :
      Array (Array (Fin 100))) |>.getD (i.val / 20) #[] |>.getD (i.val % 20) 0
  Function.Involutive.toPerm f (by unfold Function.Involutive; decide +kernel)

private instance : Equiv.Perm.HasTable 7 10 10 oddSymmetry := .ofPerm _ (by decide)

private theorem testBit_row_oddSymmetry (x y : Fin 100) :
    (row (oddSymmetry x)).testBit (oddSymmetry y) = (row x).testBit y :=
  testBit_bitRow_apply_apply_of_table (by decide +kernel) x y

private theorem sign_oddSymmetry : Equiv.Perm.sign oddSymmetry = -1 := by
  decide +kernel

private theorem not_eq_oddSymmetry_three {k g : Equiv.Perm (Fin 100)}
    (hk : k ∈ J2.stabilizerChain basePoint 3) (hg : g ∈ J2.stabilizerChain basePoint 3) :
    k 3 ≠ oddSymmetry (g 3) := by
  intro hk3
  have hkJ := ((Subgroup.mem_stabilizerChain_iff J2 basePoint).mp hk).1
  have hgJ := ((Subgroup.mem_stabilizerChain_iff J2 basePoint).mp hg).1
  have hrel (x y : Fin 100) : (row ((k⁻¹ * (oddSymmetry * g)) x)).testBit
      ((k⁻¹ * (oddSymmetry * g)) y) = (row x).testBit y := by
    simp only [Equiv.Perm.mul_apply]
    rw [testBit_row_apply_apply (inv_mem hkJ), testBit_row_oddSymmetry, testBit_row_apply_apply hgJ]
  have heq : k⁻¹ * (oddSymmetry * g) = 1 := by
    apply eq_one_of_fix_four _ hrel
    intro x hx
    apply k.injective
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    by_cases hx3 : x.val < 3
    · have hodd : ∀ y : Fin 100, y.val < 3 → oddSymmetry y = y := by decide +kernel
      rw [apply_eq_self_of_mem_stabilizerChain hg hx3, hodd x hx3,
        apply_eq_self_of_mem_stabilizerChain hk hx3]
    · have hx_eq : x = 3 := Fin.ext (by omega)
      subst hx_eq
      exact hk3.symm
  have hmem : oddSymmetry ∈ J2 := by
    have hkg : oddSymmetry * g = k := (inv_mul_eq_one.mp heq).symm
    have hodd : oddSymmetry = k * g⁻¹ := eq_mul_inv_of_mul_eq hkg
    rw [hodd]
    exact mul_mem hkJ (inv_mem hgJ)
  have hsign := Equiv.Perm.mem_alternatingGroup.mp (le_alternatingGroup hmem)
  rw [sign_oddSymmetry] at hsign
  exact absurd hsign (by decide)

private theorem not_mem_oddCandidates {g : Equiv.Perm (Fin 100)}
    (hg : g ∈ J2.stabilizerChain basePoint 3) :
    g 3 ∉ ({23, 31, 49, 97} : Finset (Fin 100)) := by
  intro hodd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hodd
  rcases hodd with h3 | h3 | h3 | h3
  · exact not_eq_oddSymmetry_three (one_mem _) hg (by rw [h3]; decide +kernel)
  · exact not_eq_oddSymmetry_three (pow_mem tailCycle_mem 3) hg (by rw [h3]; decide +kernel)
  · exact not_eq_oddSymmetry_three (pow_mem tailCycle_mem 2) hg (by rw [h3]; decide +kernel)
  · exact not_eq_oddSymmetry_three tailCycle_mem hg (by rw [h3]; decide +kernel)

/-- The orbit of `3` under the pointwise stabilizer of `{0, 1, 2}` in the ATLAS model of `J₂`. -/
theorem orbit_stabilizerChain_three :
    orbit (J2.stabilizerChain basePoint 3) (basePoint 3) =
      ({3, 6, 41, 56} : Finset (Fin 100)) := by
  have h3 : basePoint 3 = 3 := by decide +kernel
  rw [h3]
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    have hgJ := ((Subgroup.mem_stabilizerChain_iff J2 basePoint).mp g.property).1
    have hfixed : ∀ z ∈ ([0, 1, 2] : List (Fin 100)), (g : Equiv.Perm (Fin 100)) z = z := by
      intro z hz
      apply apply_eq_self_of_mem_stabilizerChain g.property
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> decide
    have hcand := testBit_bitRowCell_three _
      (testBit_bitRowCell_apply (testBit_row_apply_apply hgJ) hfixed 1 3)
    exact hcand.resolve_right (not_mem_oddCandidates g.property)
  · intro hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_orbit_self _
    · exact mem_orbit_iff.mpr ⟨⟨tailCycle ^ 3, pow_mem tailCycle_mem 3⟩, by decide +kernel⟩
    · exact mem_orbit_iff.mpr ⟨⟨tailCycle ^ 2, pow_mem tailCycle_mem 2⟩, by decide +kernel⟩
    · exact mem_orbit_iff.mpr ⟨⟨tailCycle, tailCycle_mem⟩, by decide +kernel⟩

/-- The fourth basic orbit along the base `0, 1, 2, 3` has length 4. -/
@[simp]
theorem ncard_orbit_stabilizerChain_three :
    (orbit (J2.stabilizerChain basePoint 3) (basePoint 3)).ncard = 4 := by
  rw [orbit_stabilizerChain_three, Set.ncard_coe_finset]
  decide +kernel

/-- The pointwise stabilizer of `{0, 1, 2}` in the ATLAS model of `J₂` has order 4. -/
-- Simplify before the subtype's membership predicate expands the stabilizer chain.
@[simp↓]
theorem card_stabilizerChain_three : Nat.card (J2.stabilizerChain basePoint 3) = 4 := by
  simpa only [Nat.reduceAdd, ncard_orbit_stabilizerChain_three,
    stabilizerChain_four_eq_bot, Subgroup.card_bot, mul_one] using
    (J2.ncard_orbit_mul_card_stabilizerChain_succ basePoint 3).symm

/-- The pointwise stabilizer of `{0, 1}` in the ATLAS model of `J₂` has order 96. -/
-- Simplify before the subtype's membership predicate expands the stabilizer chain.
@[simp↓]
theorem card_stabilizerChain_two : Nat.card (J2.stabilizerChain basePoint 2) = 96 := by
  simpa only [Nat.reduceAdd, ncard_orbit_stabilizer_zero_one_two,
    card_stabilizerChain_three, Nat.reduceMul] using
    (J2.ncard_orbit_mul_card_stabilizerChain_succ basePoint 2).symm

end TauCeti.Sporadic.J2
